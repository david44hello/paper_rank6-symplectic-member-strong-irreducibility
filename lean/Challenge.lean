-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SympRank6.Defs

@[expose] public section

/-!
# Compared Statements for Paper 102-1D-B

*One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six*

This challenge file declares the seven top-level Lean theorems covering all four main results
of Paper 102-1D-B (`theorem_E_parts_1_and_2`, `theorem_E_open_subgroup_transport`,
`theorem_E_part_2b_inertia`, `theorem_E_part_3_residual`, `theorem_F`, `theorem_G`, and
`proposition_A_1`), for verification by `lake comparator` against `RegistrySolution`.
-/

noncomputable section

open NumberField IsDedekindDomain Filter Topology Polynomial
open P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy

namespace SympRank6.Paper

/-- **Theorem E (Parts 1, 2, and 2(a), stated directly on the already-restricted connected field `F`).**
Hypotheses: `S : CompatibleSystem6 F`, `(p₀, ι₀)` with connected algebraic image (`hconn`) and
irreducibility (`hirr₀`), and `ext : PublishedInputsThmE S p₀ ι₀`. -/
theorem theorem_E_parts_1_and_2 {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (S.member p₀ ι₀))
    (hirr₀ : IsIrreducible (S.member p₀ ι₀))
    (ext : PublishedInputsThmE S p₀ ι₀) :
    (IsSp6Derived (S.member p₀ ι₀) →
      HasNaturalPrimeDensity (stronglyIrredPrimes S) 1) ∧
    (IsSO6Derived (S.member p₀ ι₀) →
      (∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C) →
      HasNaturalPrimeDensity (stronglyIrredPrimes S) 1) ∧
    (IsSO6Derived (S.member p₀ ι₀) →
      (ext.localForm p₀ ι₀ = .splitInnerA3 ∨ ext.localForm p₀ ι₀ = .outerA3) →
      ∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C) := by
  sorry

/-- **Theorem E (Unconditional open-subgroup transport back to the original base field `F₀`).** -/
theorem theorem_E_open_subgroup_transport {F₀ : Type*} [Field F₀] [NumberField F₀]
    (S₀ : CompatibleSystem6 F₀) (H : Subgroup (AbsGal F₀)) (hH : IsOpen (H : Set (AbsGal F₀)))
    (hdens : HasNaturalPrimeDensity (stronglyIrredPrimesOn S₀ H) 1) :
    HasNaturalPrimeDensity (stronglyIrredPrimes S₀) 1 := by
  sorry

/-- **Theorem E (Part 2(b) under the inertia hypothesis on the already-restricted connected field `F`).** -/
theorem theorem_E_part_2b_inertia {F : Type*} [Field F] [NumberField F]
    (W : WeaklyCompatibleSystem F 6)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (W.member p₀ ι₀))
    (_hso6 : IsSO6Derived (W.member p₀ ι₀))
    (ext : PublishedInputsThmE (toCompatibleSystem6 W) p₀ ι₀)
    (extI : PublishedInputsThmEInertia W ext.localForm) :
    (∀ P₀ : ℕ, ∃ (p : ℕ) (hp : Nat.Prime p), P₀ ≤ p ∧
        haveI := Fact.mk hp;
        ∃ (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
          IsIrreducible (W.member p ι)) →
      ∃ C : Polynomial (projectivePolyField (toCompatibleSystem6 W)),
        IsRegularCubicOverK (toCompatibleSystem6 W) C ∧ Irreducible C := by
  sorry

/-- **Theorem E (Part 3: residual irreducibility on `G_{F(ζ_ℓ)}` under regular weak compatibility
alone, WITHOUT uniform unipotent bad inertia, on the already-restricted connected field `F`).** -/
theorem theorem_E_part_3_residual {F : Type*} [Field F] [NumberField F]
    (W : RegularWeaklyCompatibleSystem F 6)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (W.member p₀ ι₀))
    (ext : PublishedInputsThmE W.toCompatibleSystem6 p₀ ι₀)
    (extR : PublishedInputsThmEResidual W) :
    (IsSp6Derived (W.member p₀ ι₀) ∨
      (IsSO6Derived (W.member p₀ ι₀) ∧
        ∃ C : Polynomial (projectivePolyField W.toCompatibleSystem6),
          IsRegularCubicOverK W.toCompatibleSystem6 C ∧ Irreducible C)) →
      HasDirichletPrimeDensity (residuallyIrredCyclotomicPrimes W) 1 := by
  sorry

/-- **Theorem F (Spinor test dichotomy for `SL_2 ⊗ SO_3` over any number field `F`).** -/
theorem theorem_F {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [IsGalois ℚ E]
    (W : WeaklyCompatibleSystem F 6)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hsl2so3 : IsSL2TensorSO3Derived (W.member p₀ ι₀))
    (hcoeff_in_E : Nonempty (W.coeffNumberField →+* E))
    (hF_in_E : Nonempty (F →+* E))
    (ext : PublishedInputsThmF (E := E) W p₀ ι₀) :
    (Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
      ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}) ∨
    (HasUpperDirichletPrimeDensityZero (irredSplitPrimes (E := E) W) ∧
      ∀ S : Set ℕ, (∀ p ∈ S, SplitsCompletelyIn E p) →
        HasPositiveLowerDirichletPrimeDensity S →
        ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ p ∈ S ∧
          ∀ (hp : Nat.Prime p), haveI := Fact.mk hp;
            ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsIrreducible (W.member p ι)) := by
  sorry

/-- **Theorem G (Strong irreducibility of almost all members for `SL_2 ⊗ SO_3` over an imaginary
quadratic field, or over a CM field with equal auxiliary-plane weight gap).** -/
theorem theorem_G {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [IsGalois ℚ E]
    (W : WeaklyCompatibleSystem F 6) (G : AuxPlaneWeightGaps F W)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hsl2so3 : IsSL2TensorSO3Derived (W.member p₀ ι₀))
    (hcoeff_in_E : Nonempty (W.coeffNumberField →+* E))
    (hF_in_E : Nonempty (F →+* E))
    (extF : PublishedInputsThmF (E := E) W p₀ ι₀)
    (extG : PublishedInputsThmG (E := E) W G p₀ ι₀) :
    (P102_1D.Automorphic.IsCMField F → HasEqualAuxPlaneWeightGap (E := E) W G →
      Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
        ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}) ∧
    (IsImaginaryQuadraticField F → P102_1D.Automorphic.IsCMField F →
      Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
        ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}) := by
  sorry

/-- **Proposition A.1 (Application to partition `2 + 3` in rank five over an imaginary quadratic
field).** -/
theorem proposition_A_1 {F : Type*} [Field F] [NumberField F]
    (V₅ W₅ : Submodule ℂ (AdelicGL F 5 → ℂ))
    (S₅ : RegularWeaklyCompatibleSystem F 5)
    (hIQ : IsImaginaryQuadraticField F)
    (hcusp : IsCuspidalAutomorphicRep F 5 V₅ W₅)
    (hreg : IsRegularAlgebraic F 5 V₅ W₅)
    (hatt : IsAttachedCompatibleSystem 5 V₅ W₅ S₅)
    (hpart23 : ∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ),
      HasPartition (S₅.member p₀ ι₀) {2, 3})
    (ext : PublishedInputsPropA1 V₅ W₅ S₅) :
    ∃ (P₂ : RegularWeaklyCompatibleSystem F 2) (P₃ : RegularWeaklyCompatibleSystem F 3)
      (P₂_norm : RegularWeaklyCompatibleSystem F 2) (χ : HeckeChar F) (m : ℕ)
      (E_coeff : Type) (_ : Field E_coeff) (_ : NumberField E_coeff)
      (emb_E : E_coeff →+* ℂ)
      (j₅ : S₅.coeffNumberField →+* E_coeff) (j₂ : P₂.coeffNumberField →+* E_coeff)
      (j₃ : P₃.coeffNumberField →+* E_coeff) (j₂n : P₂_norm.coeffNumberField →+* E_coeff)
      (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D) (_ : IsGalois F D)
      (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)),
      emb_E.comp j₅ = S₅.coeffEmbed ∧
      emb_E.comp j₂ = P₂.coeffEmbed ∧
      emb_E.comp j₃ = P₃.coeffEmbed ∧
      emb_E.comp j₂n = P₂_norm.coeffEmbed ∧
      (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
        IsDirectSumDecomp (S₅.member p ι) (P₂.member p ι) (P₃.member p ι) ∧
        IsStronglyIrreducible (P₂.member p ι) ∧
        IsStronglyIrreducible (P₃.member p ι)) ∧
      P102_1D.Automorphic.IsCMField D ∧
      IsCuspidalAutomorphicRep D 2 V₂ W₂ ∧
      IsRegularAlgebraic D 2 V₂ W₂ ∧
      IsAutomorphicOverExt 2 P₂ V₂ W₂ ∧
      IsAlgebraicHeckeTwist P₂ P₂_norm χ ∧
      BinaryNormalizedProperties P₂_norm m ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        v ∉ S₅.badPlaces → v ∉ P₂.badPlaces → v ∉ P₃.badPlaces →
        (S₅.goodPoly v).map S₅.coeffEmbed =
          (P₂.goodPoly v).map P₂.coeffEmbed * (P₃.goodPoly v).map P₃.coeffEmbed ∧
        ((P₃.goodPoly v).map P₃.coeffEmbed).Monic ∧
        ((P₃.goodPoly v).map P₃.coeffEmbed).natDegree = 3 ∧
        ∀ Q : Polynomial ℂ,
          (S₅.goodPoly v).map S₅.coeffEmbed = (P₂.goodPoly v).map P₂.coeffEmbed * Q →
          (P₃.goodPoly v).map P₃.coeffEmbed = Q) := by
  sorry

end SympRank6.Paper
