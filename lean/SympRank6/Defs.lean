-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import P102_1D.GaloisReps
public import P102_1D.MonodromyAndLie
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-!
# Core Definitions for Paper 102-1D-B

*One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six*

This module defines the paper-specific mathematical objects on top of `P102_1D`:
1. Natural and Dirichlet density predicates for sets of rational primes;
2. Rank-6 compatible systems (`CompatibleSystem6`, `RegularWeaklyCompatibleSystem`, and
   `WeaklyCompatibleSystem` from `P102_1D`), connected algebraic image, cyclotomic kernels
   `G_{F(ζ_ℓ)}`, and residual irreducibility;
3. Representation-theoretic and automorphic relations used in Theorem G and Proposition A.1:
   `IsAttachedCompatibleSystem`, `IsDirectSumDecomp`, `IsRestrictionToExt`,
   `IsAutomorphicOverExt`, `IsAlgebraicHeckeTwist`, `IsSymPowRep`, `HasActualPlaneWeightGaps`,
   `IsPlaneAutomorphicRealization`, and `AuxPlaneWeightGaps` (carrying the actual determinant-1
   auxiliary plane `B` and its labelled Hodge–Tate weights `{-k_τ, k_τ}`);
4. The projective polynomial field `K`, regular test polynomials, regular cubics `C_v` (12.2),
   local completions `K_u ⊆ ℚ̄_p`, and certified places (§12.2–§12.3);
5. Local adjoint forms of types `C_3` and `A_3` (§13) and explicit external literature /
   arithmetic-geometry interface records (`PublishedInputsThmE`, `PublishedInputsThmEInertia`,
   `PublishedInputsThmEResidual`, `PublishedInputsThmF`, `PublishedInputsThmG`,
   `PublishedInputsPropA1`).

**Honest scope note:** Because Mathlib v4.35.0 does not yet contain Chebotarev density for
general number-field Galois extensions, class field theory / ray-class reciprocity, `p`-adic Lie
groups and Pink's open-image theorem, local Brauer-group classification and splitting of central
simple algebras over `K_u`, crystalline lift connection and Dwork families, or automorphy lifting /
cyclic automorphic descent, the interface records below bundle specialized consequences of both the
cited external results (published theorems plus companion manuscripts/preprints `[GoI]`, `[Lo]`)
and the arithmetic-geometry bridge steps of Paper 102-1D-B §§12–16 and Appendix A. Where ambient
arithmetic objects (such as local adjoint groups or ray-class reciprocity families) are not yet
formalized in Mathlib, those interface records use abstract tags or predicates documented inline.
Likewise, local de Rham / crystalline / labelled Hodge–Tate conditions quantify over
`CanonicalLocalFontaineData F p v` (while `CanonicalBdRPlus` and `CanonicalAcris` are proved
nontrivial, constructing a full inhabitant of `CanonicalLocalFontaineData` remains an unformalized
foundational obligation).
-/

noncomputable section

open NumberField IsDedekindDomain Filter Topology
open P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy

namespace SympRank6

/-! ### 1. Natural and Dirichlet Density of Sets of Rational Primes -/

/-- Number of rational primes `p ≤ N` belonging to `S`. -/
def primeCountIn (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) : ℕ :=
  (Finset.filter (fun p => Nat.Prime p ∧ p ∈ S) (Finset.Iic N)).card

/-- A set `S : Set ℕ` of rational primes has natural density `δ` if
`|{p ≤ N : p prime, p ∈ S}| / π(N) → δ` as `N → ∞`. -/
def HasNaturalPrimeDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  open scoped Classical in
  Tendsto
    (fun N : ℕ => (primeCountIn S N : ℝ) / (Nat.primeCounting N : ℝ))
    atTop (𝓝 δ)

/-- Upper natural density of `S : Set ℕ` is at most `b`:
for every `ε > 0`, eventually `|{p ≤ N : p prime, p ∈ S}| / π(N) ≤ b + ε`. -/
def UpperNaturalPrimeDensityLe (S : Set ℕ) (b : ℝ) : Prop :=
  open scoped Classical in
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ (N : ℕ) in atTop,
      (primeCountIn S N : ℝ) / (Nat.primeCounting N : ℝ) ≤ b + ε

/-- Partial Dirichlet prime zeta sum `∑_{p ∈ S, p prime} p^{-s}` for `s : ℝ`. -/
def primeZetaSum (S : Set ℕ) (s : ℝ) : ℝ :=
  ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ S}, (p.1 : ℝ) ^ (-s)

/-- Full Dirichlet prime zeta sum `∑_{p prime} p^{-s}` for `s : ℝ`. -/
def allPrimesZetaSum (s : ℝ) : ℝ :=
  primeZetaSum Set.univ s

/-- A set `S : Set ℕ` of rational primes has Dirichlet density `δ` if
`(∑_{p ∈ S} p^{-s}) / (∑_p p^{-s}) → δ` as `s → 1⁺`. -/
def HasDirichletPrimeDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ => primeZetaSum S s / allPrimesZetaSum s) (𝓝[>] (1 : ℝ)) (𝓝 δ)

/-- Upper Dirichlet density of `S : Set ℕ` is at most `b`. -/
def UpperDirichletPrimeDensityLe (S : Set ℕ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), primeZetaSum S s / allPrimesZetaSum s ≤ b + ε

/-- Upper Dirichlet density of `S : Set ℕ` equals `0`. -/
def HasUpperDirichletPrimeDensityZero (S : Set ℕ) : Prop :=
  UpperDirichletPrimeDensityLe S 0

/-- `S : Set ℕ` has positive lower Dirichlet density. -/
def HasPositiveLowerDirichletPrimeDensity (S : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), δ ≤ primeZetaSum S s / allPrimesZetaSum s

/-! ### 2. Compatible Systems, Monodromy Types, and Residual Irreducibility -/

/-- Six-dimensional compatible system of Galois representations of `G_F` as in §12 paragraph 2:
continuous semisimple 6-dimensional representations at places `(p, ι)` of a coefficient number
field, unramified outside a fixed finite set `badPlaces` with common characteristic polynomials
`goodPoly v` away from residue characteristics, and de Rham with distinct labelled Hodge–Tate
weights. (Does NOT assume crystallinity at good places or uniform unipotent bad inertia.) -/
structure CompatibleSystem6 (F : Type*) [Field F] [NumberField F] where
  coeffNumberField : Type
  [coeffFieldInst : Field coeffNumberField]
  [coeffNumFieldInst : NumberField coeffNumberField]
  coeffEmbed : coeffNumberField →+* ℂ
  badPlaces : Finset (HeightOneSpectrum (𝓞 F))
  goodPoly : HeightOneSpectrum (𝓞 F) → Polynomial coeffNumberField
  /-- Labelled Hodge–Tate weights at each place `(p, ι)` and embedding `τ : F →+* ℂ`. -/
  htWeights : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → (F →+* ℂ) → Multiset ℤ
  htWeights_card : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (τ : F →+* ℂ),
    (htWeights p ι τ).card = 6
  htWeights_nodup : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (τ : F →+* ℂ),
    (htWeights p ι τ).Nodup
  member : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → AlgClGaloisRep F p 6
  member_semisimple : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    IsSemisimple (member p ι)
  member_unramified_and_frob : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∉ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      IsUnramifiedAt (member p ι) v ∧
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
          Matrix.charpoly ((member p ι).toGL σ).val =
            (goodPoly v).map (ι.symm.toRingHom.comp coeffEmbed)
  member_deRham : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
      ∀ (data : CanonicalLocalFontaineData F p v),
        letI := data.algQpFv
        IsDeRhamAt data (member p ι) ∧
        HasLabelledHodgeTateWeightsAt data (member p ι)
          (htWeights p ι ((ι.toRingHom.comp data.embFvAlgCl.toRingHom).comp
            (algebraMap F (v.adicCompletion F))))

attribute [instance] CompatibleSystem6.coeffFieldInst CompatibleSystem6.coeffNumFieldInst

/-- Regular weakly compatible system of `n`-dimensional `ℓ`-adic Galois representations of `G_F`
(`[BLGGT, §5.1]`): fixed distinct labelled Hodge–Tate weights independent of `(p, ι)` and
crystallinity at good coefficient places, WITHOUT the extra uniform unipotent bad-inertia
assumption of `WeaklyCompatibleSystem F n`. Used in Theorem E Part 3 and Proposition A.1. -/
structure RegularWeaklyCompatibleSystem (F : Type*) [Field F] [NumberField F] (n : ℕ) where
  coeffNumberField : Type
  [coeffFieldInst : Field coeffNumberField]
  [coeffNumFieldInst : NumberField coeffNumberField]
  coeffEmbed : coeffNumberField →+* ℂ
  badPlaces : Finset (HeightOneSpectrum (𝓞 F))
  goodPoly : HeightOneSpectrum (𝓞 F) → Polynomial coeffNumberField
  htWeights : (F →+* ℂ) → Multiset ℤ
  htWeights_card : ∀ τ, (htWeights τ).card = n
  htWeights_nodup : ∀ τ, (htWeights τ).Nodup
  member : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → AlgClGaloisRep F p n
  member_semisimple : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    IsSemisimple (member p ι)
  member_unramified_and_frob : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∉ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      IsUnramifiedAt (member p ι) v ∧
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
          Matrix.charpoly ((member p ι).toGL σ).val =
            (goodPoly v).map (ι.symm.toRingHom.comp coeffEmbed)
  member_deRham_and_crys : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
      ∀ (data : CanonicalLocalFontaineData F p v),
        letI := data.algQpFv
        IsDeRhamAt data (member p ι) ∧
        HasLabelledHodgeTateWeightsAt data (member p ι)
          (htWeights ((ι.toRingHom.comp data.embFvAlgCl.toRingHom).comp
            (algebraMap F (v.adicCompletion F)))) ∧
        (v ∉ badPlaces → IsCrystallineAt data (member p ι))

attribute [instance] RegularWeaklyCompatibleSystem.coeffFieldInst
  RegularWeaklyCompatibleSystem.coeffNumFieldInst

/-- Forget uniform unipotent bad inertia from `WeaklyCompatibleSystem F n` to obtain a
`RegularWeaklyCompatibleSystem F n`. -/
def weaklyToRegular {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (W : WeaklyCompatibleSystem F n) : RegularWeaklyCompatibleSystem F n where
  coeffNumberField := W.coeffNumberField
  coeffFieldInst := W.coeffFieldInst
  coeffNumFieldInst := W.coeffNumFieldInst
  coeffEmbed := W.coeffEmbed
  badPlaces := W.badPlaces
  goodPoly := W.goodPoly
  htWeights := W.htWeights
  htWeights_card := W.htWeights_card
  htWeights_nodup := W.htWeights_nodup
  member := W.member
  member_semisimple := W.member_semisimple
  member_unramified_and_frob := W.member_unramified_and_frob
  member_deRham_and_crys := W.member_deRham_and_crys

/-- Every `RegularWeaklyCompatibleSystem F 6` yields a `CompatibleSystem6 F`. -/
def RegularWeaklyCompatibleSystem.toCompatibleSystem6 {F : Type*} [Field F] [NumberField F]
    (W : RegularWeaklyCompatibleSystem F 6) : CompatibleSystem6 F where
  coeffNumberField := W.coeffNumberField
  coeffFieldInst := W.coeffFieldInst
  coeffNumFieldInst := W.coeffNumFieldInst
  coeffEmbed := W.coeffEmbed
  badPlaces := W.badPlaces
  goodPoly := W.goodPoly
  htWeights := fun _ _ _ τ => W.htWeights τ
  htWeights_card := fun _ _ _ τ => W.htWeights_card τ
  htWeights_nodup := fun _ _ _ τ => W.htWeights_nodup τ
  member := W.member
  member_semisimple := W.member_semisimple
  member_unramified_and_frob := W.member_unramified_and_frob
  member_deRham := fun p _ ι v hv data =>
    let h := W.member_deRham_and_crys p ι v hv data
    ⟨h.1, h.2.1⟩

/-- Every `WeaklyCompatibleSystem F 6` yields a `CompatibleSystem6 F`. -/
def toCompatibleSystem6 {F : Type*} [Field F] [NumberField F]
    (W : WeaklyCompatibleSystem F 6) : CompatibleSystem6 F :=
  (weaklyToRegular W).toCompatibleSystem6

/-- Strong irreducibility of `ρ` restricted to an open subgroup `H ≤ G_F`:
irreducible on every subgroup `U ≤ H` that is open in `G_F`. -/
def IsStronglyIrreducibleOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  ∀ U : Subgroup (AbsGal F), U ≤ H → IsOpen (U : Set (AbsGal F)) → IsIrreducibleOn ρ.toGL U

/-- `ρ` restricted to `H ≤ G_F` decomposes as an internal direct sum of irreducible
`H`-subrepresentations whose dimensions form the multiset `P` (§12.1). -/
def HasPartitionOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) (P : Multiset ℕ) : Prop :=
  ∃ (k : ℕ) (W : Fin k → Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])),
    (∀ i, ∀ g ∈ H, ∀ v ∈ W i, (ρ.toGL g).val.mulVec v ∈ W i) ∧
    (∀ i, W i ≠ ⊥ ∧ ∀ U : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      U ≤ W i → (∀ g ∈ H, ∀ v ∈ U, (ρ.toGL g).val.mulVec v ∈ U) → U = ⊥ ∨ U = W i) ∧
    iSupIndep W ∧ (⨆ i, W i) = ⊤ ∧
    P = (Finset.univ.val.map fun i => Module.finrank (AlgebraicClosure ℚ_[p]) (W i))

/-- Connected derived monodromy of `ρ` is the standard `Sp_6` action. -/
def IsSp6Derived {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  IsConjugateSubgroup (connectedDerivedMonodromy ρ.toGL) (Sp6Subgroup (AlgebraicClosure ℚ_[p]))

/-- Connected derived monodromy of `ρ` is the standard `SO_6` action. -/
def IsSO6Derived {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  IsConjugateSubgroup (connectedDerivedMonodromy ρ.toGL) (SOSubgroup (AlgebraicClosure ℚ_[p]) 6 1)

/-- Connected derived monodromy of `ρ` is the tensor action `SL_2 ⊗ SO_3`. -/
def IsSL2TensorSO3Derived {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  IsConjugateSubgroup (connectedDerivedMonodromy ρ.toGL)
    (tensorSL2SO3Subgroup (AlgebraicClosure ℚ_[p]))

/-- The algebraic monodromy group of `ρ` on `G_F` is connected (equals its Zariski identity
component). Used directly on the already-restricted field `F` in Theorem E (§12). -/
def HasConnectedImage {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  algebraicMonodromyGroup ρ.toGL = zariskiIdentityComponent (algebraicMonodromyGroup ρ.toGL)

/-- The algebraic monodromy group of `ρ` restricted to `H` is connected. -/
def HasConnectedImageOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  algebraicMonodromyGroup (ρ.toGL.comp H.subtype) =
    zariskiIdentityComponent (algebraicMonodromyGroup (ρ.toGL.comp H.subtype))

/-- The cyclotomic kernel `G_{F(ζ_ℓ)} ≤ G_F`: elements of `G_F` fixing every `ℓ`-th root of
unity in `AlgebraicClosure F`. -/
def cyclotomicKernel (F : Type*) [Field F] (ℓ : ℕ) : Subgroup (AbsGal F) where
  carrier := {σ | ∀ ζ : AlgebraicClosure F, ζ ^ ℓ = 1 → galEquiv σ ζ = ζ}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb ζ hζ := by
    change galEquiv a (galEquiv b ζ) = ζ
    rw [hb ζ hζ, ha ζ hζ]
  inv_mem' {a} ha ζ hζ := by
    change (galEquiv a).symm ζ = ζ
    conv_lhs => rw [← ha ζ hζ]
    exact (galEquiv a).symm_apply_apply ζ

/-- A `G_F`-stable integral lattice reduction of `ρ : AlgClGaloisRep F p n` modulo the maximal
ideal of a finite extension `E / ℚ_p`, landing in `GL_n(\bar{𝔽}_p)`. -/
structure ResidualReduction {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) where
  ring : Subring ρ.coeffField
  ring_int : ∀ x ∈ ring, ‖x‖ ≤ 1
  red : ring →+* AlgebraicClosure (ZMod p)
  red_maxIdeal : ∀ x : ring, ‖x.1‖ < 1 → red x = 0
  basisChange : GL (Fin n) ρ.coeffField
  barRep : AbsGal F →* GL (Fin n) (AlgebraicClosure (ZMod p))
  integral_entries : ∀ (σ : AbsGal F) (i j : Fin n),
    (basisChange⁻¹ * ρ.rep σ * basisChange).val i j ∈ ring
  barRep_compat : ∀ (σ : AbsGal F) (i j : Fin n),
    (barRep σ).val i j =
      red ⟨(basisChange⁻¹ * ρ.rep σ * basisChange).val i j, integral_entries σ i j⟩

/-- `ρ` is residually irreducible on `H ≤ G_F` if every `G_F`-stable lattice reduction
`barρ : G_F → GL_n(\bar{𝔽}_p)` is irreducible on `H` (and at least one lattice reduction exists). -/
def IsResiduallyIrreducibleOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  Nonempty (ResidualReduction ρ) ∧
    ∀ r : ResidualReduction ρ, IsIrreducibleOn r.barRep H

/-! ### 3. Automorphic Attachment, Direct-Sum Decomposition, Twists, and Symmetric Powers -/

/-- A regular weakly compatible system `S` of rank `n` over `F` is attached to an automorphic
representation `(V_π, W_π)` of `GL_n(𝔸_F)` if there is a unitary normalization `(V_R, W_R, t)`
of `(V_π, W_π)` such that every member `S.member p ι` is attached to `(V_R, W_R, t)`
(`IsAttachedMember F n V_R W_R t p ι (S.member p ι)`). -/
def IsAttachedCompatibleSystem {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (V_pi W_pi : Submodule ℂ (AdelicGL F n → ℂ))
    (S : RegularWeaklyCompatibleSystem F n) : Prop :=
  ∃ (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) (t : ℝ),
    IsUnitaryNormalization F n V_pi W_pi V_R W_R t ∧
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      IsAttachedMember F n V_R W_R t p ι (S.member p ι)

/-- `ρ` is isomorphic to the direct sum `ρ₁ ⊕ ρ₂` as a `G_F`-representation over `\bar{ℚ}_p`. -/
def IsDirectSumDecomp {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n₁ n₂ n : ℕ}
    (ρ : AlgClGaloisRep F p n) (ρ₁ : AlgClGaloisRep F p n₁) (ρ₂ : AlgClGaloisRep F p n₂) : Prop :=
  ∃ e : (Fin n → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]]
      ((Fin n₁ → AlgebraicClosure ℚ_[p]) × (Fin n₂ → AlgebraicClosure ℚ_[p])),
    ∀ (σ : AbsGal F) (v : Fin n → AlgebraicClosure ℚ_[p]),
      e ((ρ.toGL σ).val.mulVec v) =
        ((ρ₁.toGL σ).val.mulVec (e v).1, (ρ₂.toGL σ).val.mulVec (e v).2)

/-- `ρ_D : AlgClGaloisRep D p n` is the restriction of `ρ_F : AlgClGaloisRep F p n` to `G_D`
under a fixed `F`-algebra identification `e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure D`. -/
def IsRestrictionToExt {F D : Type*} [Field F] [Field D] [Algebra F D]
    {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ_F : AlgClGaloisRep F p n) (ρ_D : AlgClGaloisRep D p n) : Prop :=
  ∃ e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure D,
    ∀ σ : AbsGal D,
      ρ_D.toGL σ = ρ_F.toGL (e.trans ((σ.restrictScalars F).trans e.symm))

/-- A regular weakly compatible system `S` of rank `n` over `F` is realized automorphically
over a finite extension `D / F` by an automorphic representation `(V_D, W_D)` of `GL_n(𝔸_D)`:
`(V_D, W_D)` has a unitary normalization `(V_R, W_R, t)` such that for every `(p, ι)`, the
restriction of `S.member p ι` to `G_D` is attached to `(V_R, W_R, t)`. -/
def IsAutomorphicOverExt {F D : Type*} [Field F] [NumberField F]
    [Field D] [NumberField D] [Algebra F D] (n : ℕ)
    (S : RegularWeaklyCompatibleSystem F n)
    (V_D W_D : Submodule ℂ (AdelicGL D n → ℂ)) : Prop :=
  ∃ (V_R W_R : Submodule ℂ (AdelicGL D n → ℂ)) (t : ℝ),
    IsUnitaryNormalization D n V_D W_D V_R W_R t ∧
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      ∃ ρ_D : AlgClGaloisRep D p n,
        IsRestrictionToExt (S.member p ι) ρ_D ∧
        IsAttachedMember D n V_R W_R t p ι ρ_D

/-- Scale the roots of a polynomial `P ∈ ℂ[X]` by `c : ℂ`: sends `∑ a_i X^i` (degree `d`) to
`∑ a_i c^{d - i} X^i`, so `∏ (X - α_j)` maps to `∏ (X - c α_j)`. -/
def scalePolyRoots (P : Polynomial ℂ) (c : ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff i * c ^ (P.natDegree - i)) * Polynomial.X ^ i

/-- `P_twist` is the twist of `P_orig` by an algebraic Hecke character `χ : HeckeChar F`:
outside a finite set `S` of finite places of `F`, `χ` is unramified with uniformizer value `c`
(`HeckeCharAtPlace χ v c`), the good Frobenius polynomial of `P_twist` at `v` is
`scalePolyRoots ((P_orig.goodPoly v).map P_orig.coeffEmbed) c`, and at every `(p, ι)` the
member `P_twist.member p ι` is the twist of `P_orig.member p ι` by a character
`χ_gal : AbsGal F →* (\bar{ℚ}_p)ˣ` taking value `ι.symm c` on geometric Frobenii at `v ∉ S`, `v ∤ p`. -/
def IsAlgebraicHeckeTwist {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (P_orig P_twist : RegularWeaklyCompatibleSystem F n) (χ : HeckeChar F) : Prop :=
  IsAlgebraicHeckeChar χ ∧
  ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∃ c : ℂ, HeckeCharAtPlace χ v c ∧
        (P_twist.goodPoly v).map P_twist.coeffEmbed =
          scalePolyRoots ((P_orig.goodPoly v).map P_orig.coeffEmbed) c) ∧
    (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      ∃ (χ_gal : AbsGal F →* (AlgebraicClosure ℚ_[p])ˣ)
        (e : (Fin n → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]]
             (Fin n → AlgebraicClosure ℚ_[p])),
        (∀ σ v, e (((P_twist.member p ι).toGL σ).val.mulVec v) =
          (χ_gal σ : AlgebraicClosure ℚ_[p]) • ((P_orig.member p ι).toGL σ).val.mulVec (e v)) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ((p : 𝓞 F) ∉ v.asIdeal) →
          ∀ c : ℂ, HeckeCharAtPlace χ v c →
            ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
              ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
                ι (χ_gal σ : AlgebraicClosure ℚ_[p]) = c))

/-- `ρ_k` is the `k`-th symmetric power of a 2-dimensional Galois representation `ρ_2` over
the algebraically closed characteristic-0 field `\bar{ℚ}_p` (characterized by semisimplicity
and matching characteristic polynomials on every `σ ∈ G_D`): whenever `ρ_2(σ)` has eigenvalues
`α, β`, the characteristic polynomial of `ρ_k(σ)` is `∏_{j=0}^k (X - α^{k - j} β^j)`. -/
def IsSymPowRep {D : Type*} [Field D] {p : ℕ} [Fact p.Prime] (k : ℕ)
    (ρ_2 : AlgClGaloisRep D p 2) (ρ_k : AlgClGaloisRep D p (k + 1)) : Prop :=
  IsSemisimple ρ_k ∧
  ∀ (σ : AbsGal D) (α β : AlgebraicClosure ℚ_[p]),
    Matrix.charpoly (ρ_2.toGL σ).val =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) →
    Matrix.charpoly (ρ_k.toGL σ).val =
      ∏ j : Fin (k + 1), (Polynomial.X - Polynomial.C (α ^ (k - j.val) * β ^ j.val))

/-- Actual plane weight bases and gaps `(h₁, h₂, m₁, m₂)` of a rank-5 compatible system `S₅`
over an imaginary quadratic field `F` (§A.8): at two distinct embeddings `τ₁ ≠ τ₂` of `F`,
some member `S₅.member p ι` decomposes as `A ⊕ T` (`dim A = 2`, `dim T = 3`) where `A` is
de Rham at every `v | p` with labelled Hodge–Tate weights `{h₁, h₁ + m₁}` at `τ₁` and
`{h₂, h₂ + m₂}` at `τ₂`. -/
def HasActualPlaneWeightGaps {F : Type*} [Field F] [NumberField F]
    (S₅ : RegularWeaklyCompatibleSystem F 5) (h₁ h₂ : ℤ) (m₁ m₂ : ℕ) : Prop :=
  ∃ (τ₁ τ₂ : F →+* ℂ), τ₁ ≠ τ₂ ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (A : AlgClGaloisRep F p 2) (T : AlgClGaloisRep F p 3),
      IsDirectSumDecomp (S₅.member p ι) A T ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
        ∀ (data : CanonicalLocalFontaineData F p v),
          letI := data.algQpFv
          let τ := (ι.toRingHom.comp data.embFvAlgCl.toRingHom).comp
            (algebraMap F (v.adicCompletion F))
          IsDeRhamAt data A ∧
          (τ = τ₁ → HasLabelledHodgeTateWeightsAt data A {h₁, h₁ + (m₁ : ℤ)}) ∧
          (τ = τ₂ → HasLabelledHodgeTateWeightsAt data A {h₂, h₂ + (m₂ : ℤ)})

/-- A binary automorphic representation `(V₂, W₂)` over a finite extension `D / F` realizes
the plane constituents of `S₅` over `D`: `(V₂, W₂)` has a unitary normalization `(V_R, W_R, t)`
such that for every `(p, ι)`, `S₅.member p ι` decomposes as `A ⊕ T` (`dim A = 2, dim T = 3`)
whose plane `A` restricts on `G_D` to an attached member of `(V_R, W_R, t)`. -/
def IsPlaneAutomorphicRealization {F D : Type*} [Field F] [NumberField F]
    [Field D] [NumberField D] [Algebra F D]
    (S₅ : RegularWeaklyCompatibleSystem F 5)
    (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)) : Prop :=
  ∃ (V_R W_R : Submodule ℂ (AdelicGL D 2 → ℂ)) (t : ℝ),
    IsUnitaryNormalization D 2 V₂ W₂ V_R W_R t ∧
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      ∃ (A : AlgClGaloisRep F p 2) (T : AlgClGaloisRep F p 3) (ρ_D : AlgClGaloisRep D p 2),
        IsDirectSumDecomp (S₅.member p ι) A T ∧
        IsRestrictionToExt A ρ_D ∧
        IsAttachedMember D 2 V_R W_R t p ι ρ_D

/-! ### 4. Projective Polynomial Field `K`, Regular Cubics `C_v`, and Certified Places (§12.2–§12.3) -/

/-- The `i`-th elementary symmetric coefficient `a_i` of a degree-6 monic polynomial
`P(X) = X^6 - a_1 X^5 + a_2 X^4 - a_3 X^3 + a_4 X^2 - a_5 X + a_6`. -/
def elemSymCoeff {M : Type*} [Field M] (P : Polynomial M) (i : ℕ) : M :=
  (-1 : M) ^ i * P.coeff (6 - i)

/-- Trace `T = a_1(v)` of a degree-6 characteristic polynomial `P`. -/
def polyTrace {M : Type*} [Field M] (P : Polynomial M) : M :=
  elemSymCoeff P 1

/-- Normalized projective coefficient `a_i(v) / T^i` (§12.2). -/
def normalizedCoeff {M : Type*} [Field M] (P : Polynomial M) (i : ℕ) : M :=
  elemSymCoeff P i / (polyTrace P) ^ i

/-- Reciprocal-pair product parameter `b_v = a_6(v) / (T * a_5(v)) = d_v / T^2` (§12.2). -/
def bParam {M : Type*} [Field M] (P : Polynomial M) : M :=
  elemSymCoeff P 6 / (polyTrace P * elemSymCoeff P 5)

/-- The regular cubic `C_v(Y) = Y^3 - Y^2 + (a_2/T^2 - 3 b_v) Y - (a_3/T^3 - 2 b_v)`
determined by `P_v^*(X) = X^3 C_v(X + b_v / X)` in (12.2). -/
def regularCubic {M : Type*} [Field M] (P : Polynomial M) : Polynomial M :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 +
    Polynomial.C (normalizedCoeff P 2 - 3 * bParam P) * Polynomial.X -
    Polynomial.C (normalizedCoeff P 3 - 2 * bParam P)

/-- A regular test polynomial (§12.2): monic of degree 6, nonzero trace `T ≠ 0`, nonzero `a_5`,
and separable (six distinct roots in an algebraic closure). -/
def IsRegularTestPoly {M : Type*} [Field M] (P : Polynomial M) : Prop :=
  P.Monic ∧ P.natDegree = 6 ∧ polyTrace P ≠ 0 ∧ elemSymCoeff P 5 ≠ 0 ∧ P.Separable

/-- The projective polynomial field `K = ℚ(a_i(v) / T^i : T ≠ 0, 1 ≤ i ≤ 6)` inside the
coefficient number field of `S` (§12.2), formed on the already-restricted connected field `F`. -/
def projectivePolyField {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) : IntermediateField ℚ S.coeffNumberField :=
  IntermediateField.adjoin ℚ
    {x : S.coeffNumberField |
      ∃ (v : HeightOneSpectrum (𝓞 F)) (i : ℕ),
        v ∉ S.badPlaces ∧ polyTrace (S.goodPoly v) ≠ 0 ∧ 1 ≤ i ∧ i ≤ 6 ∧
        x = normalizedCoeff (S.goodPoly v) i}

/-- A cubic polynomial `C` over `K = projectivePolyField S` is a regular cubic attached to `S`
if it is the `regularCubic` of `S.goodPoly v` for some good regular test place `v`. -/
def IsRegularCubicOverK {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) (C : Polynomial (projectivePolyField S)) : Prop :=
  ∃ v : HeightOneSpectrum (𝓞 F),
    v ∉ S.badPlaces ∧ IsRegularTestPoly (S.goodPoly v) ∧
    C.map (projectivePolyField S).val.toRingHom = regularCubic (S.goodPoly v)

/-- The canonical embedding `K →+* \bar{ℚ}_p` induced by a coefficient isomorphism
`ι : \bar{ℚ}_p ≃+* ℂ`. -/
def coeffToPadic {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) :
    projectivePolyField S →+* AlgebraicClosure ℚ_[p] :=
  (ι.symm.toRingHom.comp S.coeffEmbed).comp (projectivePolyField S).val.toRingHom

/-- The completion `k = K_u` inside `\bar{ℚ}_p` at the place `u` induced by `emb : K →+* \bar{ℚ}_p`:
since `K / ℚ` is finite, `ℚ_p(emb(K))` is a finite (hence complete) extension of `ℚ_p`. -/
def localCompletionField {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (emb : K →+* AlgebraicClosure ℚ_[p]) :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] (Set.range emb)

/-- Canonical ring homomorphism `K →+* K_u` landing inside `localCompletionField emb`. -/
def toLocalCompletion {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (emb : K →+* AlgebraicClosure ℚ_[p]) :
    K →+* localCompletionField emb where
  toFun x := ⟨emb x, IntermediateField.subset_adjoin ℚ_[p] (Set.range emb) ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one emb)
  map_mul' a b := Subtype.ext (map_mul emb a b)
  map_zero' := Subtype.ext (map_zero emb)
  map_add' a b := Subtype.ext (map_add emb a b)

/-- A cubic polynomial over a field `k` splits completely into 3 linear factors over `k`. -/
def SplitsCompletelyCubic {k : Type*} [Field k] (C : Polynomial k) : Prop :=
  ∃ s₁ s₂ s₃ : k,
    C = (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) *
      (Polynomial.X - Polynomial.C s₃)

/-- A place `u` of `K` (represented by `(p, ι)`) is **certified** (§12.3) if there exist two good
regular test places `v₁, v₂ ∉ badPlaces` away from `p` whose cubics `C_{v₁}, C_{v₂}` over `K`
are respectively irreducible and completely split over the completion `K_u`. -/
def IsCertifiedPlace {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) : Prop :=
  let emb := coeffToPadic S p ι
  ∃ (v₁ v₂ : HeightOneSpectrum (𝓞 F))
    (C₁ C₂ : Polynomial (projectivePolyField S)),
    v₁ ∉ S.badPlaces ∧ ((p : 𝓞 F) ∉ v₁.asIdeal) ∧ IsRegularTestPoly (S.goodPoly v₁) ∧
    C₁.map (projectivePolyField S).val.toRingHom = regularCubic (S.goodPoly v₁) ∧
    Irreducible (C₁.map (toLocalCompletion emb)) ∧
    v₂ ∉ S.badPlaces ∧ ((p : 𝓞 F) ∉ v₂.asIdeal) ∧ IsRegularTestPoly (S.goodPoly v₂) ∧
    C₂.map (projectivePolyField S).val.toRingHom = regularCubic (S.goodPoly v₂) ∧
    SplitsCompletelyCubic (C₂.map (toLocalCompletion emb))

/-! ### 5. Local Forms of Types `C_3` and `A_3` (§13) -/

/-- Enumeration tagging the local adjoint `k`-form classification (§13, `[Sc, §§4.5 & 5.4]`):
- `symplectic`: `k`-form of type `C_3` (split `Sp_6` or rank-3 quaternion hermitian);
- `splitInnerA3`: split inner form `PGL_4` of type `A_3`;
- `outerA3`: outer form `PU_4(C/k)` of type `A_3`;
- `nonsplitInnerA3`: nonsplit inner form `PGL_1(B)` (`deg B = 4`, index `e ∈ {2, 4}`) of type `A_3`.
Note: because Mathlib v4.35.0 does not yet formalize local Brauer-group classification and
splitting of adjoint `k`-forms over `K_u`, the assignment `localForm : (p, ι) → LocalFormType`
is supplied by `PublishedInputsThmE`. -/
inductive LocalFormType
  | symplectic
  | splitInnerA3
  | outerA3
  | nonsplitInnerA3
  deriving DecidableEq

/-- An `S_3`-action pattern on 3 roots of a separable cubic over a local field `k`:
`split` (trivial, `1+1+1`), `quadLine` (transposition, `1+2`), or `irred` (3-cycle / transitive). -/
inductive CubicLocalPattern
  | split
  | quadLine
  | irred
  deriving DecidableEq

/-! ### 6. Weight-Zero Subsets and Partition Classification Helpers (§12.1) -/

/-- The six weights `±e_1, ±e_2, ±e_3` of the standard representation of `Sp_6` or `SO_6`,
encoded as functions `Fin 3 → ℤ`: indices `0,1,2` give `+e_0,+e_1,+e_2` and `3,4,5` give
`-e_0,-e_1,-e_2`. -/
def stdSixWeight (i : Fin 6) : Fin 3 → ℤ :=
  fun j =>
    if i.val = j.val then 1
    else if i.val = j.val + 3 then -1
    else 0

/-- A subset `S ⊆ Fin 6` is a union of opposite pairs `{j, j+3}`. -/
def IsUnionOfOppositePairs (S : Finset (Fin 6)) : Prop :=
  ∀ j : Fin 3, (⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ : Fin 6) ∈ S ↔
    (⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩ : Fin 6) ∈ S

/-! ### 7. Additional Paper Objects for Theorems F, G, and Proposition A.1 -/

/-- A rational prime `p` splits completely in a number field `E`: every embedding
`E →+* \bar{ℚ}_p` lands in `ℚ_p` (§15, Theorem F). -/
def SplitsCompletelyIn (E : Type*) [Field E] [NumberField E] (p : ℕ) : Prop :=
  ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
    ∀ τ : E →+* AlgebraicClosure ℚ_[p],
      Set.range τ ⊆ Set.range (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))

/-- An imaginary quadratic number field: degree 2 over `ℚ` and totally complex (§16, Theorem G,
Proposition A.1). -/
def IsImaginaryQuadraticField (F : Type*) [Field F] [NumberField F] : Prop :=
  Module.finrank ℚ F = 2 ∧ NumberField.IsTotallyComplex F

/-- The `4 × 4` flip operator `τ(e_i ⊗ e_j) = e_j ⊗ e_i` on `K^2 ⊗ K^2` (§16.1). -/
def flipMatrix (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

/-- The tensor product of two `2 × 2` alternating area pairings `J_2 ⊗ J_2` on `K^2 ⊗ K^2`,
giving a symmetric nondegenerate bilinear form on `K^4` (§16.1). -/
def symAreaForm (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![0,  0,  0, 1;
     0,  0, -1, 0;
     0, -1,  0, 0;
     1,  0,  0, 0]

/-- Ordered product of `f` elements `g : Fin f → G` in a group `G` (used in §14.3 cycle-product
uniformity). -/
def cycleOrderedProd {G : Type*} [Group G] : ∀ {f : ℕ}, (Fin f → G) → G
  | 0, _ => 1
  | _ + 1, g => g 0 * cycleOrderedProd (fun i => g i.succ)

/-- Strongly irreducible rational primes for a compatible system `S` on an open subgroup `H ≤ G_F`. -/
def stronglyIrredPrimesOn {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) (H : Subgroup (AbsGal F)) : Set ℕ :=
  {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
    ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsStronglyIrreducibleOn (S.member p ι) H}

/-- Strongly irreducible rational primes on `G_F`. -/
def stronglyIrredPrimes {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F) : Set ℕ :=
  {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
    ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsStronglyIrreducible (S.member p ι)}

/-- Rational primes `ℓ` where every member of a regular weakly compatible system `W` above `ℓ`
is residually irreducible on `G_{F(ζ_ℓ)}` (Theorem E(3)). -/
def residuallyIrredCyclotomicPrimes {F : Type*} [Field F] [NumberField F]
    (W : RegularWeaklyCompatibleSystem F 6) : Set ℕ :=
  {ℓ : ℕ | ∃ hℓ : Nat.Prime ℓ, haveI := Fact.mk hℓ;
    ∀ ι : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ,
      IsResiduallyIrreducibleOn (W.member ℓ ι) (cyclotomicKernel F ℓ)}

/-- Rational primes completely split in `E` admitting at least one irreducible member of `W`
(Theorem F). -/
def irredSplitPrimes {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (W : WeaklyCompatibleSystem F 6) : Set ℕ :=
  {p : ℕ | SplitsCompletelyIn E p ∧ ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
    ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsIrreducible (W.member p ι)}

/-- Auxiliary plane `B` and its labelled Hodge–Tate half-gap data for reducible members of an
`SL_2 ⊗ SO_3` compatible system (`[GoI, (9.2)]`, §15.1, §16 Theorem G):
at every reducible choice `(p, ι)`, carries an actual strongly irreducible determinant-1 plane
`auxPlane p ι : AlgClGaloisRep F p 2` such that `W.member p ι` has the characteristic polynomials
of `A ⊗ (1 ⊕ auxPlane p ι)` for some `A : AlgClGaloisRep F p 2` on `G_F` (no explicit intertwiner
is stored), with `auxPlane p ι` de Rham at every `v | p` (for every local Fontaine package `data`)
with symmetric labelled Hodge–Tate weights `{-(gap p ι τ), gap p ι τ}` (actual weight gap
`2 * gap p ι τ`), together with a uniform upper bound
`gap_bdd : ∃ B, ∀ p ι τ, ¬ IsIrreducible (W.member p ι) → gap p ι τ ≤ B`. -/
structure AuxPlaneWeightGaps (F : Type*) [Field F] [NumberField F]
    (W : WeaklyCompatibleSystem F 6) where
  auxPlane : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → AlgClGaloisRep F p 2
  gap : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → (F →+* ℂ) → ℤ
  auxPlane_det_one : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    ¬ IsIrreducible (W.member p ι) →
    ∀ σ : AbsGal F, ((auxPlane p ι).toGL σ).val.det = 1
  auxPlane_strongly_irred : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    ¬ IsIrreducible (W.member p ι) →
    IsStronglyIrreducible (auxPlane p ι)
  auxPlane_in_decomp : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    ¬ IsIrreducible (W.member p ι) →
    ∃ A : AlgClGaloisRep F p 2,
      ∀ (σ : AbsGal F) (a₁ a₂ b₁ b₂ : AlgebraicClosure ℚ_[p]),
        Matrix.charpoly (A.toGL σ).val =
          (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) →
        Matrix.charpoly ((auxPlane p ι).toGL σ).val =
          (Polynomial.X - Polynomial.C b₁) * (Polynomial.X - Polynomial.C b₂) →
        Matrix.charpoly ((W.member p ι).toGL σ).val =
          (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
          (Polynomial.X - Polynomial.C (a₁ * b₁)) * (Polynomial.X - Polynomial.C (a₁ * b₂)) *
          (Polynomial.X - Polynomial.C (a₂ * b₁)) * (Polynomial.X - Polynomial.C (a₂ * b₂))
  auxPlane_deRham_ht : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    ¬ IsIrreducible (W.member p ι) →
    ∀ (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
      ∀ (data : CanonicalLocalFontaineData F p v),
        letI := data.algQpFv
        let τ := (ι.toRingHom.comp data.embFvAlgCl.toRingHom).comp
          (algebraMap F (v.adicCompletion F))
        IsDeRhamAt data (auxPlane p ι) ∧
        HasLabelledHodgeTateWeightsAt data (auxPlane p ι) {-(gap p ι τ), gap p ι τ}
  gap_pos : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (τ : F →+* ℂ),
    ¬ IsIrreducible (W.member p ι) → 0 < gap p ι τ
  gap_bdd : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (τ : F →+* ℂ),
    ¬ IsIrreducible (W.member p ι) → gap p ι τ ≤ B

/-- Equal weight-gap condition of Theorem G over a CM field `F`: at all sufficiently large
reducible choices above completely split primes in `E`, the auxiliary plane `B = G.auxPlane p ι`
has the same labelled Hodge–Tate half-gap `G.gap p ι τ` (equivalently, the same weight gap
`2 * G.gap p ι τ`) at every embedding `τ : F →+* ℂ`. -/
def HasEqualAuxPlaneWeightGap {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (W : WeaklyCompatibleSystem F 6) (G : AuxPlaneWeightGaps F W) : Prop :=
  ∃ P₀ : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), P₀ ≤ p → SplitsCompletelyIn E p →
    haveI := Fact.mk hp;
    ∀ (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ), ¬ IsIrreducible (W.member p ι) →
      ∀ (τ₁ τ₂ : F →+* ℂ), G.gap p ι τ₁ = G.gap p ι τ₂

/-- Explicit `3 × 3` matrix of the conjugation action `Ad(g) : X ↦ g X g⁻¹` on the traceless
`2 × 2` basis `E_0 = [[1, 0], [0, -1]]`, `E_1 = [[0, 1], [0, 0]]`, `E_2 = [[0, 0], [1, 0]]`
(§15.2–§15.3; in `char ≠ 2`, `Ad⁰(V) ≃ Sym²(V) ⊗ det(V)⁻¹`, which has equivalent irreducibility). -/
def adSL2Mat {K : Type*} [Field K] (g : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  let Δ := a * d - b * c
  !![(a * d + b * c) / Δ, -a * c / Δ, b * d / Δ;
     -2 * a * b / Δ,      a ^ 2 / Δ,  -(b ^ 2) / Δ;
     2 * c * d / Δ,       -(c ^ 2) / Δ, d ^ 2 / Δ]

/-- Elementary upper unipotent matrix `[[1, x], [0, 1]] ∈ GL_2(K)` (§A.2). -/
def upperUnip {K : Type*} [Field K] (x : K) : GL (Fin 2) K :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Elementary lower unipotent matrix `[[1, 0], [y, 1]] ∈ GL_2(K)` (§A.2). -/
def lowerUnip {K : Type*} [Field K] (y : K) : GL (Fin 2) K :=
  ⟨!![1, 0; y, 1], !![1, 0; -y, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Section 13.4 matrix-lattice model `𝒯 = {X ∈ M_e(R) : tr X = 0, subdiagonal ∈ ϖR}`
inside `M_e(R)` (used for the elementary submodule obstruction of `LocalCubics.lean`). -/
def cyclicOrderTraceZeroSubmodule (R : Type*) [CommRing R] (ϖ : R) (e : ℕ) :
    Submodule R (Matrix (Fin e) (Fin e) R) where
  carrier := {X | X.trace = 0 ∧ ∀ i j : Fin e, j < i → ∃ r : R, X i j = ϖ * r}
  zero_mem' := ⟨Matrix.trace_zero _ _, fun _ _ _ => ⟨0, by simp⟩⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero],
     fun i j hij => by
       obtain ⟨rx, hrx⟩ := hX.2 i j hij
       obtain ⟨ry, hry⟩ := hY.2 i j hij
       exact ⟨rx + ry, by simp [hrx, hry, mul_add]⟩⟩
  smul_mem' := fun c {X} hX =>
    ⟨by rw [Matrix.trace_smul, hX.1, smul_zero],
     fun i j hij => by
       obtain ⟨rx, hrx⟩ := hX.2 i j hij
       exact ⟨c * rx, by simp [hrx]; ring⟩⟩

/-- Section 13.4 radical sublattice model `𝒫` inside `cyclicOrderTraceZeroSubmodule R ϖ e`
(diagonal and subdiagonal entries divisible by `ϖ`). -/
def cyclicOrderRadicalSubmodule (R : Type*) [CommRing R] (ϖ : R) (e : ℕ) :
    Submodule R (cyclicOrderTraceZeroSubmodule R ϖ e) where
  carrier := {X | ∀ i j : Fin e, j ≤ i → ∃ r : R, X.1 i j = ϖ * r}
  zero_mem' := fun _ _ _ => ⟨0, by simp⟩
  add_mem' := fun {X Y} hX hY i j hij => by
    obtain ⟨rx, hrx⟩ := hX i j hij
    obtain ⟨ry, hry⟩ := hY i j hij
    exact ⟨rx + ry, by change X.1 i j + Y.1 i j = _; rw [hrx, hry, mul_add]⟩
  smul_mem' := fun c {X} hX i j hij => by
    obtain ⟨rx, hrx⟩ := hX i j hij
    exact ⟨c * rx, by change c * X.1 i j = _; rw [hrx]; ring⟩

/-! ### 8. External Literature & Arithmetic-Geometry Interface Records -/

/-- External literature and arithmetic-geometry interface inputs for Theorem E (§§12–14),
stated directly over the already-restricted number field `F` where `S.member p₀ ι₀` has
connected algebraic image (so `K = projectivePolyField S`, `C_v`, and `IsCertifiedPlace` are
formed over the exact connected field per `paper.tex` §12).
- Directly invoked Lean proofs in `Statements.lean`: weight-subset & even-partition classification,
  `equal_block_scalars_of_linearIndependent`, `regularCubic_identity`, `not_irreducible_cubic_of_root`,
  `galois_transitive_on_irred_cubic_roots`, `certified_rules_out_2_2_2`,
  `cubic_irreducible_of_map_irreducible`, `sym2_and_wedge2_trace_identities`,
  `a3EigenMatrix_isUnit_det`, `s3_pow_inductive_top`, `galois_full_group_cycle_failure_fraction_le`,
  `exists_N_union_bound_lt`, `hasNaturalPrimeDensity_one_of_compl_upper_le`.
- Standalone supporting proofs in `Proofs/{CubicAlgebra,LocalCubics,DensityCounting}.lean`:
  `regularCubic_roots_distinct`, coordinate matrix identities supporting Lemma 13.1,
  `s4_has_fixed_point_of_local_filtration`, `s3_joint_group_exists_three_cycle_and_one`,
  Goursat & subdirect simple product lemmas.
- Note: `localForm` is an externally supplied enumeration tag, and `chebotarev_galois_cube_tower`
  supplies abstract finite-group tower data `(h, Q, G_N, orb, a)` together with the Chebotarev
  upper-density bound once `G_N = ⊤`. -/
structure PublishedInputsThmE {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) where
  /-- Externally supplied local adjoint `K_u`-form classification tag (§13, `[Sc]`). -/
  localForm : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → LocalFormType
  /-- Consistency of `localForm` with `IsSp6Derived` at `(p₀, ι₀)`. -/
  localForm_sp6 : IsSp6Derived (S.member p₀ ι₀) → localForm p₀ ι₀ = .symplectic
  /-- Consistency of `localForm` with `IsSO6Derived` at `(p₀, ι₀)`. -/
  localForm_so6 : IsSO6Derived (S.member p₀ ι₀) →
    localForm p₀ ι₀ = .splitInnerA3 ∨ localForm p₀ ι₀ = .outerA3 ∨ localForm p₀ ι₀ = .nonsplitInnerA3
  /-- `[GoI, §§2.2 & 2.4]` + §12.1 block-stability bridge: given connected image on `G_F`, any
  member of `S` not strongly irreducible decomposes into irreducible summands whose dimensions
  come from nonempty zero-sum subsets of `{±e_1, ±e_2, ±e_3}`. -/
  goI_partition_weights :
    HasConnectedImage (S.member p₀ ι₀) →
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      ¬ IsStronglyIrreducible (S.member p ι) →
      ∃ P : Multiset ℕ, HasPartition (S.member p ι) P ∧ P.sum = 6 ∧ P ≠ {6} ∧
        ∀ d ∈ P, ∃ W : Finset (Fin 6), W.Nonempty ∧
          (∀ j : Fin 3, ∑ i ∈ W, stdSixWeight i j = 0) ∧ d = W.card
  /-- `[GoI, §2.2]`, Burnside/Artin–Wedderburn trace independence, and §12.3 projective-comparison
  bridge: supplies abstract linearly independent functionals `(Γ₀, m, t, c, α)` (not formally
  identified with actual block trace functions) satisfying the coset relation (from which
  `equal_block_scalars_of_linearIndependent` proves equal scalars), and given equal scalars plus
  `regularCubic_identity`, supplies the `K_u`-rational cubic root (in `2 + 4`) or simultaneous
  permutation homomorphism `ψ : Aut(\bar{ℚ}_p / K_u) →* S_3` (in `2 + 2 + 2`). -/
  burnside_projective_comparison :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (P : Multiset ℕ),
      ¬ IsStronglyIrreducible (S.member p ι) →
      HasPartition (S.member p ι) P →
      ∃ (Γ₀ : Type) (m : ℕ)
        (t : Fin m → (Γ₀ → AlgebraicClosure ℚ_[p]))
        (c : Fin m → AlgebraicClosure ℚ_[p])
        (α : AlgebraicClosure ℚ_[p]),
        LinearIndependent (AlgebraicClosure ℚ_[p]) t ∧
        (∀ x : Γ₀, ∑ j : Fin m, c j * t j x = α * ∑ j : Fin m, t j x) ∧
        ((∀ j : Fin m, c j = α) →
          (∀ (r₁ r₂ r₃ d : AlgebraicClosure ℚ_[p]),
            r₁ ≠ 0 → r₂ ≠ 0 → r₃ ≠ 0 → d ≠ 0 →
            (r₁ + d / r₁) + (r₂ + d / r₂) + (r₃ + d / r₃) ≠ 0 →
            let T := (r₁ + d / r₁) + (r₂ + d / r₂) + (r₃ + d / r₃)
            let P6 : Polynomial (AlgebraicClosure ℚ_[p]) :=
              ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C (d / r₁))) *
              ((Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C (d / r₂))) *
              ((Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C (d / r₃)))
            regularCubic P6 =
              (Polynomial.X - Polynomial.C ((r₁ + d / r₁) / T)) *
              (Polynomial.X - Polynomial.C ((r₂ + d / r₂) / T)) *
              (Polynomial.X - Polynomial.C ((r₃ + d / r₃) / T))) →
          (P = {2, 4} →
            ∀ (v : HeightOneSpectrum (𝓞 F)) (C : Polynomial (projectivePolyField S)),
              v ∉ S.badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
              IsRegularTestPoly (S.goodPoly v) →
              C.map (projectivePolyField S).val.toRingHom = regularCubic (S.goodPoly v) →
              ∃ s : localCompletionField (coeffToPadic S p ι),
                (C.map (toLocalCompletion (coeffToPadic S p ι))).eval s = 0) ∧
          (P = {2, 2, 2} →
            let emb := coeffToPadic S p ι
            let ku := localCompletionField emb
            ∃ ψ : (AlgebraicClosure ℚ_[p] ≃ₐ[ku] AlgebraicClosure ℚ_[p]) →* Equiv.Perm (Fin 3),
              ∀ (v : HeightOneSpectrum (𝓞 F)) (C : Polynomial (projectivePolyField S)),
                v ∉ S.badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
                IsRegularTestPoly (S.goodPoly v) →
                C.map (projectivePolyField S).val.toRingHom = regularCubic (S.goodPoly v) →
                ∃ s : Fin 3 → AlgebraicClosure ℚ_[p],
                  Function.Injective s ∧
                  (∀ i, Polynomial.aeval (s i) (C.map (toLocalCompletion emb)) = 0) ∧
                  (∀ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ku] AlgebraicClosure ℚ_[p]) (i : Fin 3),
                    σ (s i) = s (ψ σ i))))
  /-- `[Pi, Prop 0.6(a) & Thm 0.7]`, `[Sc, §§4.5 & 5.4]`, Krasner's lemma, Chebotarev, and the
  §13.1–§13.2 `p`-adic exponential / openness bridge: produces a locally irreducible regular cubic
  at any irreducible place tagged `symplectic`, `splitInnerA3`, or `outerA3`. -/
  pink_schoeneberg_local_irred_cubic :
    HasConnectedImage (S.member p₀ ι₀) →
    (∀ (r : Fin 6 → ℚ) (d : ℚ),
      (∑ i : Fin 6, ∑ j : Fin 6, if i ≤ j then r i * r j else 0) / d =
        ((∑ i : Fin 6, r i) ^ 2 - ∑ i : Fin 6, ∑ j : Fin 6, if i < j then r i * r j else 0) / d) →
    (∃ M : Matrix (Fin 3) (Fin 3) ℚ, IsUnit M.det ∧
      ∀ (b : Fin 3 → ℚ) (i : Fin 3), M.mulVec b i = b i - ∑ j : Fin 3, b j) →
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
      (localForm p ι = .symplectic ∨ localForm p ι = .splitInnerA3 ∨ localForm p ι = .outerA3) →
      IsIrreducible (S.member p ι) →
      ∃ C : Polynomial (projectivePolyField S),
        IsRegularCubicOverK S C ∧
        Irreducible (C.map (toLocalCompletion (coeffToPadic S p ι)))
  /-- `[Pi]`, `[Sc]`, `[Mi, Ch. III (29)]`, `[St, Tag 074Z]`, Krasner's lemma, finite Chebotarev
  density, and the §§13.1, 13.3, 14.1–14.3 Galois-tower bridge: supplies abstract finite-group
  tower data `(h, Q, G_N, f, orb, a)` with step-by-step inertia 3-cycles and transpositions
  (so `s3_pow_inductive_top` proves `G_N = ⊤`) and the Chebotarev upper-density bound once `G_N = ⊤`. -/
  chebotarev_galois_cube_tower :
    HasConnectedImage (S.member p₀ ι₀) →
    (IsSp6Derived (S.member p₀ ι₀) ∨
      (IsSO6Derived (S.member p₀ ι₀) ∧
        ∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C)) →
    ∃ (h : ℕ) (Q : Type) (_ : Fintype Q) (_ : Nonempty Q),
      0 < h ∧
      ∀ N : ℕ,
        ∃ (G_N : Subgroup (Fin (h * N) → Equiv.Perm (Fin 3)))
          (f : Q → Fin h → ℕ)
          (orb : (σ : Q) → (r : Fin h) → Fin (f σ r + 1) → Fin h)
          (a : (σ : Q) → (r : Fin h) → Fin N → Fin (f σ r + 1) → Equiv.Perm (Fin 3)),
          (∀ (σ : Q) (r : Fin h), Function.Injective (orb σ r)) ∧
          (∀ m : Fin (h * N),
            (∃ g ∈ G_N, (∀ i : Fin (h * N), i < m → g i = 1) ∧ orderOf (g m) = 3) ∧
            (∃ g ∈ G_N, (∀ i : Fin (h * N), i < m → g i = 1) ∧ orderOf (g m) = 2)) ∧
          (G_N = ⊤ →
            let ret (σ : Q) (x : Fin h → Fin N → Equiv.Perm (Fin 3)) (r : Fin h) (col : Fin N) :=
              cycleOrderedProd (fun i => a σ r col i * x (orb σ r i) col)
            let bad := Finset.univ.filter (fun p : Q × (Fin h → Fin N → Equiv.Perm (Fin 3)) =>
              ∃ r : Fin h, (∀ col, orderOf (ret p.1 p.2 r col) ≠ 3) ∨ (∀ col, ret p.1 p.2 r col ≠ 1))
            UpperNaturalPrimeDensityLe
              {p : ℕ | Nat.Prime p ∧ ¬ (∃ hp : Nat.Prime p, haveI := Fact.mk hp;
                ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsCertifiedPlace S p ι)}
              ((bad.card : ℝ) / ((Fintype.card Q : ℝ) * ((6 ^ N) ^ h : ℝ))))

/-- External literature and arithmetic-geometry interface input for Theorem E Part 2(b) under
the inertia hypothesis (`[Hu, Thm 3.12(v)]`, `[GoI, §9.3]`, and the §13.4 cyclic-order
commutator lift bridge). Note: because `LocalCubics.cyclic_div_alg_lattice_obstruction` rules
out `P.map ϖT.mkQ = ⊥ ∨ P.map ϖT.mkQ = ⊤` for every commutative ring `R`, non-unit `ϖ`, and
`e ∈ {2, 4}`, this interface field is logically equivalent to the §13.4 arithmetic exclusion of
`nonsplitInnerA3` at sufficiently large irreducible places. -/
structure PublishedInputsThmEInertia {F : Type*} [Field F] [NumberField F]
    (W : WeaklyCompatibleSystem F 6)
    (localForm : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → LocalFormType) where
  hui_large_inner_lattice :
    ∃ P₀ : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), P₀ ≤ p →
      haveI := Fact.mk hp;
      ∀ (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
        IsIrreducible (W.member p ι) →
        localForm p ι = .nonsplitInnerA3 →
        ∃ (R : Type) (_ : CommRing R) (ϖ : R) (e : ℕ),
          ¬ IsUnit ϖ ∧ (e = 2 ∨ e = 4) ∧
          let T := cyclicOrderTraceZeroSubmodule R ϖ e
          let P := cyclicOrderRadicalSubmodule R ϖ e
          let ϖT : Submodule R T := LinearMap.range (LinearMap.lsmul R T ϖ)
          P.map ϖT.mkQ = ⊥ ∨ P.map ϖT.mkQ = ⊤

/-- External literature interface inputs for Theorem E Part 3 on a `RegularWeaklyCompatibleSystem F 6`
(NO uniform unipotent bad inertia needed): `[BLGGT, Prop 5.3.2]` plus the Tauberian natural-to-Dirichlet
density theorem. -/
structure PublishedInputsThmEResidual {F : Type*} [Field F] [NumberField F]
    (W : RegularWeaklyCompatibleSystem F 6) where
  /-- `[BLGGT, Prop 5.3.2]`: for a regular weakly compatible system `W`, there is a set `D` of
  rational primes of Dirichlet density `1` such that for every `ℓ ∈ D` and every `ι`, if
  `W.member ℓ ι` is irreducible on `G_F`, then `W.member ℓ ι` is residually irreducible on
  `G_{F(ζ_ℓ)}`. -/
  blggt_prop_5_3_2 :
    ∃ D : Set ℕ, HasDirichletPrimeDensity D 1 ∧
      ∀ (ℓ : ℕ) (hℓ : Nat.Prime ℓ), ℓ ∈ D →
        haveI := Fact.mk hℓ;
        ∀ (ι : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ),
          IsIrreducible (W.member ℓ ι) →
          IsResiduallyIrreducibleOn (W.member ℓ ι) (cyclotomicKernel F ℓ)
  /-- Standard Tauberian / Abel summation theorem: natural prime density `1` implies Dirichlet
  prime density `1`. -/
  natural_density_one_implies_dirichlet :
    ∀ S : Set ℕ, HasNaturalPrimeDensity S 1 → HasDirichletPrimeDensity S 1

/-- External literature and arithmetic-geometry interface inputs for Theorem F (§15).
Combines cited external results (`[FT]` Feit–Thompson, `[GoI, §§9.1–9.3]`, `[Pi]`, multiquadratic
Chebotarev) with the arithmetic-geometry bridges of Paper 102-1D-B §§15.1–15.4 (quaternion
descent, ray-class reciprocity (15.2), pro-`p` congruence lift, Pink openness, and multiquadratic
Chebotarev).
- Directly invoked Lean proofs in `Statements.lean`: `so3_adjoint_trace_formula` (unnumbered
  adjoint trace identity of §15.2), `normal_ab_odd_subgroup_is_scalar_of_irred_and_adIrred`,
  `commutator_contains_neg_one_of_feit_thompson`, split `split_odd_val_witness` and
  `cayley_transform_identity_15_3`, `f2_linear_independent_of_triangular_odd_val`,
  `upperDirichletPrimeDensityLe_biUnion`, `dirichlet_density_zero_of_exp_bound`, and
  `exists_large_of_pos_lower_sub_upper_zero`.
- Standalone supporting proof: coordinate-free `quaternion_cayley_transform_identity_15_3`.
- Note: `IsSpinorTestFamily`, residual groups `G`, valuations `v`, and covering sets `Sq I` are
  abstractly typed inside this interface record; their arithmetic identification with Frobenius
  traces, ray-principal generators, and square-class prescriptions is part of the §§15.1–15.4 bridge. -/
structure PublishedInputsThmF {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [IsGalois ℚ E]
    (W : WeaklyCompatibleSystem F 6)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) where
  /-- `[FT]` (Feit–Thompson odd order theorem): every finite odd-order subgroup of `GL_2(K)`
  is solvable. -/
  feit_thompson :
    ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod p)))) [Finite H],
      Odd (Nat.card H) → Group.IsSolvable H
  /-- Abstract interface predicate marking an `N`-element family `(f_v, τ(α_v))` of recovered
  Frobenius traces (15.1) and ray-principal generators (15.2). -/
  IsSpinorTestFamily : ∀ (N : ℕ), (Fin N → Eˣ) → (Fin N → (F →+* E) → Eˣ) → Prop
  /-- `[GoI, §§9.1–9.3]`, `[Pi]`, and the §§15.1 & 15.3 pro-`p` lift / Pink openness / Chebotarev
  bridge: supplies odd primes `p_j` and finite subgroups `G_j ≤ GL_2(\bar{𝔽}_{p_j})` acting
  irreducibly on `K^2` and on `sl_2` (via `adSL2Mat`, `Ad⁰ ≃ Sym² ⊗ det⁻¹`); once our Lean proof
  derives `-1 ∈ [G_j, G_j]` and the split Cayley-transform witness (15.3), supplies an
  `IsSpinorTestFamily` and valuation homomorphisms `v j` with triangular odd valuations. -/
  goI_pink_odd_val_sequence :
    IsSL2TensorSO3Derived (W.member p₀ ι₀) →
    Nonempty (W.coeffNumberField →+* E) →
    Nonempty (F →+* E) →
    ¬ Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
      ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)} →
    ∀ N : ℕ,
      ∃ (p : Fin N → ℕ) (_hp : ∀ j, Fact (p j).Prime)
        (_hodd : ∀ j, (2 : AlgebraicClosure (ZMod (p j))) ≠ 0)
        (G : ∀ j, Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod (p j)))))
        (_hfin : ∀ j, Finite (G j)),
        (∀ j (U : Submodule (AlgebraicClosure (ZMod (p j)))
            (Fin 2 → AlgebraicClosure (ZMod (p j)))),
          (∀ g ∈ G j, ∀ v ∈ U, g.val.mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
        (∀ j (U : Submodule (AlgebraicClosure (ZMod (p j)))
            (Fin 3 → AlgebraicClosure (ZMod (p j)))),
          (∀ g ∈ G j, ∀ v ∈ U, (adSL2Mat g.val).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
        ((∀ j, ∃ a ∈ (commutator (G j)).map (G j).subtype,
            (a : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod (p j)))) = -1) →
          (∀ j, ∃ X : Matrix (Fin 2) (Fin 2) ℚ,
            X.trace = 0 ∧ X.det = -((p j : ℚ)) ∧ 1 + X.det ≠ 0 ∧
            let g := -(1 - X) * ((1 + X.det)⁻¹ • (1 - X))
            g.det = 1 ∧ 2 + g.trace = 4 * X.det / (1 + X.det)) →
          ∃ (f : Fin N → Eˣ) (τ_α : Fin N → (F →+* E) → Eˣ)
            (v : Fin N → (Eˣ →* Multiplicative ℤ)),
            IsSpinorTestFamily N f τ_α ∧
            (∀ j, Odd (Multiplicative.toAdd (v j (f j)))) ∧
            (∀ i j, i < j → Even (Multiplicative.toAdd (v j (f i)))) ∧
            (∀ i j (τ : F →+* E), Even (Multiplicative.toAdd (v j (τ_α i τ)))))
  /-- Ray-class reciprocity (15.2) (§15.2), multiquadratic Chebotarev density (§15.4), and the
  §15.2 quaternion-descent / quadratic-character bridge: given our proved unnumbered adjoint
  trace identity `tr(Ad g) + 1 = (tr g)^2 / det g` and an `IsSpinorTestFamily`, supplies a finite
  exception set `E_fin` and covering sets `Sq I` (`I : Finset (F →+* E)`) with upper Dirichlet
  density `≤ (1 / 2)^N` whenever `x_I` is `𝔽_2`-linearly independent in `Eˣ / E^{×2}`. -/
  milne_reciprocity_and_chebotarev :
    IsSL2TensorSO3Derived (W.member p₀ ι₀) →
    Nonempty (W.coeffNumberField →+* E) →
    Nonempty (F →+* E) →
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ), g.det ≠ 0 →
      (adSL2Mat g).trace + 1 = g.trace ^ 2 / g.det) →
    ∀ (N : ℕ) (f : Fin N → Eˣ) (τ_α : Fin N → (F →+* E) → Eˣ),
      IsSpinorTestFamily N f τ_α →
      ∃ (E_fin : Set ℕ) (Sq : Finset (F →+* E) → Set ℕ),
        E_fin.Finite ∧
        irredSplitPrimes (E := E) W ⊆ (⋃ I : Finset (F →+* E), Sq I) ∪ E_fin ∧
        ∀ I : Finset (F →+* E),
          let x_I : Fin N → Eˣ := fun j => f j * (∏ τ ∈ I, τ_α j τ)⁻¹
          (∀ (S : Finset (Fin N)) (y : Eˣ), (∏ j ∈ S, x_I j) = y ^ 2 → S = ∅) →
          UpperDirichletPrimeDensityLe (Sq I) ((1 / 2 : ℝ) ^ N)

/-- External literature and arithmetic-geometry interface inputs for Theorem G (§16 & §§A.1–A.6).
- Directly invoked Lean proofs in `Statements.lean`: `flip_matrix_sq_and_det`,
  `flip_preserves_sym_area_form`, `distinct_tensor_weights_of_ne_gaps`,
  `real_weil_rank4_det_pos_one`, `pigeonhole_weight_list`, `sl2_le_of_elementary_unipotents`,
  `lubin_tate_tensor_exponents`, `residual_eigenvalues_distinct_at_p`,
  `residual_scalar_check_at_p`, `residual_eigenvalues_distinct_at_r`, and
  `residual_scalar_check_at_r`.
- Standalone supporting proofs in `TwoPrimeAndRank5.lean`: `diag_single_entry_det` and
  `rank_one_diff_no_common_invariant_subspace`.
- Honest strength disclosure: `blggt_cor_4_5_2_tensor_induction` supplies the §16.1 totally-real
  rank-4 sign comparison once weight distinctness and area-form preservation are proved, and
  `bcgnt_preparatory_prime_sequence` supplies the §§A.1–A.6 two-prime potential-automorphy
  contradiction once pigeonhole, `SL_2` generation, Lubin–Tate exponents, and the residual
  eigenvalue/scalar checks at `p` and `r` are proved. -/
structure PublishedInputsThmG {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [IsGalois ℚ E]
    (W : WeaklyCompatibleSystem F 6) (G : AuxPlaneWeightGaps F W)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) where
  /-- `[Ca, §2]`, `[Hu, Thm 3.12(v)]`, `[BLGGT, Lemma 1.4.3(2) & Cor 4.5.2]`, `[GoI, §11.1]`,
  and the §16.1 tensor-induction bridge: over an imaginary quadratic field `F`, at sufficiently
  large reducible choices above completely split primes, once `distinct_tensor_weights_of_ne_gaps`
  and `flip_preserves_sym_area_form` are supplied, asserts the resulting totally-real rank-4 sign
  equality `det(flipMatrix ℤ) = (-1)^a (-1)^a (-1)^(4h)` (without constructing the rank-4 cusp). -/
  blggt_cor_4_5_2_tensor_induction :
    IsImaginaryQuadraticField F →
    ∃ P₀ : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), P₀ ≤ p → SplitsCompletelyIn E p →
      haveI := Fact.mk hp;
      ∀ (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ), ¬ IsIrreducible (W.member p ι) →
        ∀ (τ₁ τ₂ : F →+* ℂ),
          Function.Injective (![G.gap p ι τ₁ + G.gap p ι τ₂, G.gap p ι τ₁ - G.gap p ι τ₂,
            -G.gap p ι τ₁ + G.gap p ι τ₂, -G.gap p ι τ₁ - G.gap p ι τ₂] : Fin 4 → ℤ) →
          ((symAreaForm ℤ).transpose = symAreaForm ℤ ∧
           (symAreaForm ℤ).det = 1 ∧
           (flipMatrix ℤ).transpose * symAreaForm ℤ * flipMatrix ℤ = symAreaForm ℤ) →
          ∃ a h : ℕ, (flipMatrix ℤ).det =
            ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ (4 * h))
  /-- `[BCGNT, Thm 3.2.1, §§4–5, Prop 6.2.3]`, `[BLGGT, Lemma 5.3.1(3)]`, `[MT, Thm 1.3]`,
  `[Qi, Lemma 3.6]`, `[Wa, Thm 4.1]`, `[AC, Ch. III Thm 4.2]`, and the §16.2 / §§A.1–A.6
  two-prime lifting contradiction bridge: supplies abstract primes `P`, labels `k`, residual
  subgroups `H_res`, and the resulting contradiction once pigeonhole, `SL_2` generation,
  Lubin–Tate exponents, and the conditional algebraic eigenvalue/scalar identities at `p` and `r`
  are fed in (without formally identifying `k` with `G.gap` or `H_res` with reductions of
  `G.auxPlane`; note the `r`-distinctness premise below is specialized to `(ZMod (P j))ˣ`). -/
  bcgnt_preparatory_prime_sequence :
    P102_1D.Automorphic.IsCMField F →
    HasEqualAuxPlaneWeightGap (E := E) W G →
    (∀ S : Set ℕ, (∀ p ∈ S, SplitsCompletelyIn E p) →
      HasPositiveLowerDirichletPrimeDensity S →
      ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ p ∈ S ∧
        ∀ (hp : Nat.Prime p), haveI := Fact.mk hp;
          ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsIrreducible (W.member p ι)) →
    ∀ B : ℕ,
      (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (τ : F →+* ℂ),
        ¬ IsIrreducible (W.member p ι) → G.gap p ι τ ≤ B) →
      ∃ (P : Fin (B + 1) → ℕ) (_hP : ∀ i, Fact (P i).Prime)
        (k : Fin (B + 1) → Fin B)
        (H_res : ∀ i, Subgroup (GL (Fin 2) (ZMod (P i)))),
        (∀ i j, i < j → P i < P j) ∧
        (∀ i (x : ZMod (P i)), upperUnip x ∈ H_res i) ∧
        (∀ i (y : ZMod (P i)), lowerUnip y ∈ H_res i) ∧
        (∀ (i j : Fin (B + 1)), i < j → k i = k j →
          let m := 2 * ((k i).val + 1)
          P102_1D.Monodromy.SLSubgroup (ZMod (P i)) 2 ≤ H_res i →
          P102_1D.Monodromy.SLSubgroup (ZMod (P j)) 2 ≤ H_res j →
          (∃ e : Fin 2 × Fin m ≃ Fin (2 * m), ∀ (a : Fin 2) (b : Fin m),
            (m * (1 - a.val) + (m - 1 - b.val), m * a.val + b.val) =
              (2 * m - 1 - (e (a, b)).val, (e (a, b)).val)) →
          (∀ (β : (ZMod (P i))ˣ), (∀ t : ℕ, 0 < t → t < 2 * m → (β ^ 2) ^ t ≠ 1) →
            Function.Injective (fun p : Fin 2 × Fin m =>
              if p.1 = 0 then β⁻¹ * (β ^ 2) ^ (2 * p.2.val) else β * (β ^ 2) ^ (2 * p.2.val))) →
          (∀ (γ : ZMod (P i)),
            ((γ ^ m) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (P i)))).det = γ ^ (2 * m) ∧
            ((γ ^ (m - 1)) • (1 : Matrix (Fin m) (Fin m) (ZMod (P i)))).det = γ ^ (m * (m - 1)) ∧
            (γ ^ (m - 1)) * (γ ^ (m - 1)) = γ ^ (2 * (m - 1))) →
          (∀ (ζ α : (ZMod (P j))ˣ), ζ ^ m = 1 →
            (∀ t : ℕ, 0 < t → t < m → ζ ^ t ≠ 1) → α ^ m ≠ 1 →
            Function.Injective (fun p : Fin 2 × Fin m =>
              if p.1 = 0 then ζ ^ p.2.val else α * ζ ^ p.2.val)) →
          (∀ (γ : (ZMod (P j))ˣ),
            (∏ r : Fin m, (((γ : ZMod (P j)) ^ 2)⁻¹) ^ r.val) =
              ((γ : ZMod (P j))⁻¹) ^ (m * (m - 1)) ∧
            ((((γ : ZMod (P j))⁻¹ ^ (m ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (P j)))).det =
              ((γ : ZMod (P j))⁻¹) ^ (2 * m ^ 2))) →
          False)

/-- Pure weight-`m` and potentially automorphic symmetric powers predicate for a normalized binary
regular weakly compatible system (`[BCGNT, Thm 7.2.1]`, Proposition A.1):
1. `m ≥ 1` and `P₂.htWeights τ = {0, m}` at every embedding `τ : F →+* ℂ`;
2. Algebraic purity of weight `m` across EVERY complex embedding `τ_coeff : P₂.coeffNumberField →+* ℂ`;
3. For every `k : ℕ`, `Sym^k(P₂)` is potentially automorphic (memberwise outside finite
   exceptional sets, i.e. weak potential automorphy as in `[BCGNT, Def. 6.1.2(3)]`; the purity
   upgrade of `[BCGNT, Lemma 6.1.4]` to good-place automorphy outside `P₂.badPlaces` remains
   external): there exists a finite CM extension `D / F` Galois over `ℚ` and `F`, and a regular
   algebraic cuspidal representation `(V_k, W_k)` of `GL_{k+1}(𝔸_D)` (with unitary normalization
   `(V_R, W_R, t)`) realizing `Sym^k(P₂.member p ι |_{G_D})` at every `(p, ι)` via
   `IsRestrictionToExt`, `IsSymPowRep k`, and `IsAttachedMember`. -/
structure BinaryNormalizedProperties {F : Type*} [Field F] [NumberField F]
    (P₂ : RegularWeaklyCompatibleSystem F 2) (m : ℕ) where
  weight_pos : 1 ≤ m
  weights_eq : ∀ τ : F →+* ℂ, P₂.htWeights τ = {0, (m : ℤ)}
  pure_of_weight_m :
    ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ P₂.badPlaces →
      ∀ (τ_coeff : P₂.coeffNumberField →+* ℂ) (α : ℂ),
        Polynomial.aeval α ((P₂.goodPoly v).map τ_coeff) = 0 →
        ‖α‖ = (placeNorm F v : ℝ) ^ ((m : ℝ) / 2)
  sym_powers_potentially_automorphic :
    ∀ k : ℕ, ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D)
      (_ : IsGalois ℚ D) (_ : IsGalois F D),
      P102_1D.Automorphic.IsCMField D ∧
      ∃ (V_k W_k : Submodule ℂ (AdelicGL D (k + 1) → ℂ))
        (V_R W_R : Submodule ℂ (AdelicGL D (k + 1) → ℂ)) (t : ℝ),
        IsCuspidalAutomorphicRep D (k + 1) V_k W_k ∧
        IsRegularAlgebraic D (k + 1) V_k W_k ∧
        IsUnitaryNormalization D (k + 1) V_k W_k V_R W_R t ∧
        ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
          ∃ (ρ_D : AlgClGaloisRep D p 2) (ρ_k : AlgClGaloisRep D p (k + 1)),
            IsRestrictionToExt (P₂.member p ι) ρ_D ∧
            IsSymPowRep k ρ_D ρ_k ∧
            IsAttachedMember D (k + 1) V_R W_R t p ι ρ_k

/-- External literature and arithmetic-geometry interface inputs for Proposition A.1 (§§A.7–A.9),
parameterized by a regular algebraic cuspidal representation `(V₅, W₅)` of `GL_5(𝔸_F)` and its
attached regular weakly compatible system `S₅ : RegularWeaklyCompatibleSystem F 5`.
Uses genuine definitions (`IsAttachedCompatibleSystem`, `HasActualPlaneWeightGaps`,
`IsPlaneAutomorphicRealization`, `IsAutomorphicOverExt`, `IsAlgebraicHeckeTwist`,
`IsDirectSumDecomp`, `BinaryNormalizedProperties`) with zero uninterpreted predicates.
Directly invoked Lean proofs in `Statements.lean`: `rank5_distinct_sums_of_ne_gaps`,
`flip_preserves_sym_area_form`, `flip_matrix_sq_and_det`, `real_weil_rank4_det_pos_one`,
`lubin_tate_tensor_exponents`, and `rank5_complement_poly_unique` (the equal-gap derivation and
`m = 1` vs `m ≥ 2` case split live in `Statements.lean`). -/
structure PublishedInputsPropA1 {F : Type*} [Field F] [NumberField F]
    (V₅ W₅ : Submodule ℂ (AdelicGL F 5 → ℂ))
    (S₅ : RegularWeaklyCompatibleSystem F 5) where
  /-- `[Lo, Thms B & D(1)]`, `[CG, Prop 2.5]`, `[Pa, Thm 1.0.4]`, `[BLGGT, Cor 4.5.2]`, and the
  §A.8 tensor-induction bridge: produces actual plane weight bases and gaps
  `HasActualPlaneWeightGaps S₅ h₁ h₂ m₁ m₂` (`m₁, m₂ ≥ 1`) and the totally-real rank-4 sign
  comparison when `rank5_distinct_sums_of_ne_gaps` and `flip_preserves_sym_area_form` hold. -/
  lo_and_weight_gap_comparison :
    IsImaginaryQuadraticField F →
    IsCuspidalAutomorphicRep F 5 V₅ W₅ →
    IsRegularAlgebraic F 5 V₅ W₅ →
    IsAttachedCompatibleSystem 5 V₅ W₅ S₅ →
    (∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ),
      HasPartition (S₅.member p₀ ι₀) {2, 3}) →
    ∃ (h₁ h₂ : ℤ) (m₁ m₂ : ℕ), HasActualPlaneWeightGaps S₅ h₁ h₂ m₁ m₂ ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
      (Function.Injective (![h₁ + h₂, h₁ + h₂ + (m₂ : ℤ), h₁ + h₂ + (m₁ : ℤ),
          h₁ + h₂ + (m₁ : ℤ) + (m₂ : ℤ)] : Fin 4 → ℤ) →
        ((symAreaForm ℤ).transpose = symAreaForm ℤ ∧
         (symAreaForm ℤ).det = 1 ∧
         (flipMatrix ℤ).transpose * symAreaForm ℤ * flipMatrix ℤ = symAreaForm ℤ) →
        ∃ a h : ℕ, (flipMatrix ℤ).det =
          ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ (4 * h)))
  /-- `[ACC, Thm 6.1.1 & proof of Thm 7.1.11]` and the §A.7 gap-one lifting bridge. -/
  acc_gap_one_lift :
    IsImaginaryQuadraticField F →
    IsCuspidalAutomorphicRep F 5 V₅ W₅ →
    IsRegularAlgebraic F 5 V₅ W₅ →
    IsAttachedCompatibleSystem 5 V₅ W₅ S₅ →
    (∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ),
      HasPartition (S₅.member p₀ ι₀) {2, 3}) →
    ∀ (h₁ h₂ : ℤ) (m₁ m₂ : ℕ), HasActualPlaneWeightGaps S₅ h₁ h₂ m₁ m₂ → m₁ = m₂ → m₁ = 1 →
      ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D) (_ : IsGalois F D)
        (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)),
        P102_1D.Automorphic.IsCMField D ∧
        IsCuspidalAutomorphicRep D 2 V₂ W₂ ∧
        IsRegularAlgebraic D 2 V₂ W₂ ∧
        IsPlaneAutomorphicRealization S₅ V₂ W₂
  /-- `[BCGNT, Thm 3.2.1, Lemma 5.3.3, Prop 6.2.3]` + `[BLGGT, Lemma 5.3.1(3)]` and the
  §§A.1–A.6 gap-`m ≥ 2` lifting bridge. -/
  bcgnt_gap_ge_two_lift :
    IsImaginaryQuadraticField F →
    IsCuspidalAutomorphicRep F 5 V₅ W₅ →
    IsRegularAlgebraic F 5 V₅ W₅ →
    IsAttachedCompatibleSystem 5 V₅ W₅ S₅ →
    (∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ),
      HasPartition (S₅.member p₀ ι₀) {2, 3}) →
    ∀ (h₁ h₂ : ℤ) (m₁ m₂ : ℕ), HasActualPlaneWeightGaps S₅ h₁ h₂ m₁ m₂ → m₁ = m₂ → 2 ≤ m₁ →
      (∃ e : Fin 2 × Fin m₁ ≃ Fin (2 * m₁), ∀ (a : Fin 2) (b : Fin m₁),
        (m₁ * (1 - a.val) + (m₁ - 1 - b.val), m₁ * a.val + b.val) =
          (2 * m₁ - 1 - (e (a, b)).val, (e (a, b)).val)) →
      ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D) (_ : IsGalois F D)
        (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)),
        P102_1D.Automorphic.IsCMField D ∧
        IsCuspidalAutomorphicRep D 2 V₂ W₂ ∧
        IsRegularAlgebraic D 2 V₂ W₂ ∧
        IsPlaneAutomorphicRealization S₅ V₂ W₂
  /-- `[AC, Ch. III Thm 4.2]` + `[BCGNT, Thm 7.2.1]` and the §A.9 cyclic Frobenius descent bridge:
  produces the plane system `P₂`, complementary triple system `P₃`, algebraic Hecke twist
  `(χ, P₂_norm)`, common finite coefficient-field enlargement `E_coeff`, memberwise strongly
  irreducible decomposition `S₅ ≃ P₂ ⊕ P₃`, automorphic realization of `P₂` by `(V₂, W₂)` over `D`,
  `BinaryNormalizedProperties P₂_norm m₁`, and the good-place factorization `P_5 = P_2 * P_3`. -/
  ac_cyclic_descent_and_bcgnt_7_2_1 :
    IsAttachedCompatibleSystem 5 V₅ W₅ S₅ →
    (∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ),
      HasPartition (S₅.member p₀ ι₀) {2, 3}) →
    ∀ (h₁ h₂ : ℤ) (m₁ m₂ : ℕ), HasActualPlaneWeightGaps S₅ h₁ h₂ m₁ m₂ → m₁ = m₂ → 1 ≤ m₁ →
      ∀ (D : Type) [Field D] [NumberField D] [Algebra F D] [IsGalois F D]
        (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)),
        P102_1D.Automorphic.IsCMField D →
        IsCuspidalAutomorphicRep D 2 V₂ W₂ →
        IsRegularAlgebraic D 2 V₂ W₂ →
        IsPlaneAutomorphicRealization S₅ V₂ W₂ →
        ∃ (P₂ : RegularWeaklyCompatibleSystem F 2) (P₃ : RegularWeaklyCompatibleSystem F 3)
          (P₂_norm : RegularWeaklyCompatibleSystem F 2) (χ : HeckeChar F)
          (E_coeff : Type) (_ : Field E_coeff) (_ : NumberField E_coeff)
          (emb_E : E_coeff →+* ℂ)
          (j₅ : S₅.coeffNumberField →+* E_coeff) (j₂ : P₂.coeffNumberField →+* E_coeff)
          (j₃ : P₃.coeffNumberField →+* E_coeff) (j₂n : P₂_norm.coeffNumberField →+* E_coeff),
          emb_E.comp j₅ = S₅.coeffEmbed ∧
          emb_E.comp j₂ = P₂.coeffEmbed ∧
          emb_E.comp j₃ = P₃.coeffEmbed ∧
          emb_E.comp j₂n = P₂_norm.coeffEmbed ∧
          (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
            IsDirectSumDecomp (S₅.member p ι) (P₂.member p ι) (P₃.member p ι) ∧
            IsStronglyIrreducible (P₂.member p ι) ∧
            IsStronglyIrreducible (P₃.member p ι)) ∧
          IsAutomorphicOverExt 2 P₂ V₂ W₂ ∧
          IsAlgebraicHeckeTwist P₂ P₂_norm χ ∧
          BinaryNormalizedProperties P₂_norm m₁ ∧
          (∀ v : HeightOneSpectrum (𝓞 F),
            v ∉ S₅.badPlaces → v ∉ P₂.badPlaces → v ∉ P₃.badPlaces →
            (S₅.goodPoly v).Monic ∧ (S₅.goodPoly v).natDegree = 5 ∧
            (P₂.goodPoly v).Monic ∧ (P₂.goodPoly v).natDegree = 2 ∧
            (S₅.goodPoly v).map S₅.coeffEmbed =
              (P₂.goodPoly v).map P₂.coeffEmbed * (P₃.goodPoly v).map P₃.coeffEmbed)

end SympRank6
