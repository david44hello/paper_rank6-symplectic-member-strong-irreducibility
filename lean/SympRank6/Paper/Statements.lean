-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import SympRank6.Proofs.CubicAlgebra
public import SympRank6.Proofs.LocalCubics
public import SympRank6.Proofs.DensityCounting
public import SympRank6.Proofs.SpinorTest
public import SympRank6.Proofs.TwoPrimeAndRank5

@[expose] public section

/-!
# Statements of Paper 102-1D-B

*One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six*

This module exports the seven top-level Lean theorems covering the four main results of Paper
102-1D-B (`theorem_E_parts_1_and_2`, `theorem_E_open_subgroup_transport`,
`theorem_E_part_2b_inertia`, `theorem_E_part_3_residual`, `theorem_F`, `theorem_G`, and
`proposition_A_1`), using zero custom postulates and zero open goals.

**Honest scope & interface summary:** Theorem E's open-subgroup transport
(`theorem_E_open_subgroup_transport`) is proved unconditionally from Mathlib. For the remaining
conditional theorems, external results from the bibliography (including companion preprints
`[GoI]` and `[Lo]`) AND the arithmetic-geometry bridge steps of Paper 102-1D-B §§12–16 and
Appendix A whose ambient objects are not yet in Mathlib v4.35.0 (Chebotarev density for Galois
towers, class field theory / ray-class reciprocity, `p`-adic Lie groups and Pink openness,
local Brauer-group classification and splitting over `K_u`, crystalline lift connection / Dwork
families, and automorphy lifting / cyclic descent) are passed explicitly as specialized typed
interface hypotheses
(`PublishedInputsThmE`, `PublishedInputsThmEInertia`, `PublishedInputsThmEResidual`,
`PublishedInputsThmF`, `PublishedInputsThmG`, `PublishedInputsPropA1`). The core algebraic,
group-theoretic, matrix-lattice, commutator, split Cayley-transform, odd-valuation, density,
pigeonhole, `SL_2`-generation, conditional algebraic eigenvalue/scalar identities at `p` and `r`,
Lubin–Tate, and polynomial-uniqueness deductions
are proved in `SympRank6.Proofs.*` and invoked directly below, while additional supporting lemmas
(including coordinate matrix identities supporting Lemma 13.1, the §13.3 `S_4` filtration
fixed-point theorem, the §14.1 abstract `S_3` subgroup theorem, Goursat / subdirect simple
products, coordinate-free quaternion Cayley transform, diagonal determinant identity, and rank-1
difference irreducibility) are proved standalone in `SympRank6.Proofs.*`.
-/

noncomputable section

open NumberField IsDedekindDomain Filter Topology Polynomial
open P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy
open SympRank6.CubicAlgebra SympRank6.LocalCubics SympRank6.DensityCounting
open SympRank6.SpinorTest SympRank6.TwoPrimeAndRank5

namespace SympRank6.Paper

/-! ### Internal Drivers for Theorem E (§§12.3 & 14.3) -/

/-- Section 12.3 certification theorem on the already-restricted connected field `F`:
at any certified place `(p, ι)` of `K = projectivePolyField S`, the member `S.member p ι`
is strongly irreducible on `G_F`. -/
private theorem certified_implies_strongly_irred {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (S.member p₀ ι₀))
    (ext : PublishedInputsThmE S p₀ ι₀)
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (hcert : IsCertifiedPlace S p ι) :
    IsStronglyIrreducible (S.member p ι) := by
  by_contra hnot
  -- Step 1 (§12.1): weight-zero subsets have even cardinality, forcing partition `2+4` or `2+2+2`
  obtain ⟨P, hPpart, hPsum, hPne6, hPwt⟩ := ext.goI_partition_weights hconn p ι hnot
  have hPpos : ∀ d ∈ P, 0 < d := fun d hd => by
    obtain ⟨W, hWne, _, rfl⟩ := hPwt d hd
    exact Finset.Nonempty.card_pos hWne
  have hPeven : ∀ d ∈ P, Even d := fun d hd => by
    obtain ⟨W, _, hWsum, rfl⟩ := hPwt d hd
    exact opposite_pairs_even_card W (zero_sum_weights_is_opposite_pairs W hWsum)
  have hPcases : P = {2, 4} ∨ P = {2, 2, 2} := by
    rcases even_partitions_of_six P hPpos hPeven hPsum with h6 | h24 | h222
    · exact absurd h6 hPne6
    · exact Or.inl h24
    · exact Or.inr h222
  -- Step 2 (§§12.2–12.3): linear independence of the abstractly supplied functionals forces equal
  -- scalars, and `regularCubic_identity` supplies the exact cubic root factorization (12.2)!
  obtain ⟨Γ₀, m, t, c, α, ht_ind, hcoset, hblock_of_eq⟩ :=
    ext.burnside_projective_comparison p ι P hnot hPpart
  have hc_eq : ∀ j : Fin m, c j = α :=
    equal_block_scalars_of_linearIndependent t ht_ind c α hcoset
  have hcub_id : ∀ (r₁ r₂ r₃ d : AlgebraicClosure ℚ_[p]),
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
        (Polynomial.X - Polynomial.C ((r₃ + d / r₃) / T)) := fun r₁ r₂ r₃ d hr₁ hr₂ hr₃ hd hT =>
    (regularCubic_identity r₁ r₂ r₃ d hr₁ hr₂ hr₃ hd hT).2.2.1
  have hblock := hblock_of_eq hc_eq hcub_id
  -- Step 3 (§12.3): unpack certified place (`C₁` irreducible, `C₂` completely split over `K_u`)
  rcases hcert with ⟨v₁, v₂, C₁, C₂, hv₁_bad, hv₁_p, hv₁_reg, hC₁_eq, hC₁_irr,
    hv₂_bad, hv₂_p, hv₂_reg, hC₂_eq, hC₂_split⟩
  let emb := coeffToPadic S p ι
  let ku := localCompletionField emb
  have hC₁_deg : (C₁.map (toLocalCompletion emb)).natDegree = 3 := by
    have h1 : (C₁.map (projectivePolyField S).val.toRingHom).natDegree = 3 := by
      rw [hC₁_eq]; exact (regularCubic_monic_and_deg _).2
    rw [Polynomial.natDegree_map_eq_of_injective (projectivePolyField S).val.toRingHom.injective] at h1
    rw [Polynomial.natDegree_map_eq_of_injective (toLocalCompletion emb).injective, h1]
  rcases hPcases with h24 | h222
  · obtain ⟨s, hs⟩ := hblock.1 h24 v₁ C₁ hv₁_bad hv₁_p hv₁_reg hC₁_eq
    exact not_irreducible_cubic_of_root (C₁.map (toLocalCompletion emb)) hC₁_deg s hs hC₁_irr
  · obtain ⟨ψ, hψ⟩ := hblock.2 h222
    obtain ⟨s₁, hs₁_inj, hs₁_root, hs₁_act⟩ := hψ v₁ C₁ hv₁_bad hv₁_p hv₁_reg hC₁_eq
    obtain ⟨s₂, hs₂_inj, hs₂_root, hs₂_act⟩ := hψ v₂ C₂ hv₂_bad hv₂_p hv₂_reg hC₂_eq
    have h₁_trans : ∀ i j : Fin 3,
        ∃ σ : AlgebraicClosure ℚ_[p] ≃ₐ[ku] AlgebraicClosure ℚ_[p], σ (s₁ i) = s₁ j :=
      galois_transitive_on_irred_cubic_roots (C₁.map (toLocalCompletion emb)) hC₁_irr s₁ hs₁_root
    have h₂_split_fix : ∀ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ku] AlgebraicClosure ℚ_[p]) (i : Fin 3),
        σ (s₂ i) = s₂ i := by
      intro σ i
      rcases hC₂_split with ⟨a, b, c_root, habc⟩
      have hri := hs₂_root i
      rw [habc, map_mul, map_mul, map_sub, map_sub, map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C] at hri
      rcases mul_eq_zero.mp hri with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hEq : s₂ i = algebraMap ku (AlgebraicClosure ℚ_[p]) a := sub_eq_zero.mp h1
          rw [hEq, AlgEquiv.commutes]
        · have hEq : s₂ i = algebraMap ku (AlgebraicClosure ℚ_[p]) b := sub_eq_zero.mp h2
          rw [hEq, AlgEquiv.commutes]
      · have hEq : s₂ i = algebraMap ku (AlgebraicClosure ℚ_[p]) c_root := sub_eq_zero.mp h3
        rw [hEq, AlgEquiv.commutes]
    exact certified_rules_out_2_2_2 ψ s₁ s₂ hs₁_inj hs₂_inj hs₁_act hs₂_act h₁_trans h₂_split_fix

/-- Section 14.2–14.3 core density deduction: proves `G_N = (S_3)^{hN}` inductively via
`s3_pow_inductive_top`, bounds the full `Q × (S_3)^{hN}` failure fraction via
`galois_full_group_cycle_failure_fraction_le`, lets `N → ∞` via `exists_N_union_bound_lt`,
and concludes natural density `1` via `hasNaturalPrimeDensity_one_of_compl_upper_le`. -/
private theorem natural_density_one_of_positive_case {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (S.member p₀ ι₀))
    (ext : PublishedInputsThmE S p₀ ι₀)
    (hpos : IsSp6Derived (S.member p₀ ι₀) ∨
      (IsSO6Derived (S.member p₀ ι₀) ∧
        ∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C)) :
    HasNaturalPrimeDensity (stronglyIrredPrimes S) 1 := by
  obtain ⟨h, Q, _, _, _hh_pos, hNtower⟩ := ext.chebotarev_galois_cube_tower hconn hpos
  have hprod_eq : ∀ (m : ℕ) (g : Fin m → Equiv.Perm (Fin 3)),
      cycleOrderedProd g = finOrderedProd g := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro g; exact congr_arg (g 0 * ·) (ih fun i => g i.succ)
  apply hasNaturalPrimeDensity_one_of_compl_upper_le (stronglyIrredPrimes S)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_N_union_bound_lt h hε
  obtain ⟨G_N, f, orb, a, horb_inj, hG_step, hcheb_of_top⟩ := hNtower N
  have hG_top : G_N = ⊤ := s3_pow_inductive_top (h * N) G_N hG_step
  have hcheb := hcheb_of_top hG_top
  have hfrac_le :
      let ret (σ : Q) (x : Fin h → Fin N → Equiv.Perm (Fin 3)) (r : Fin h) (col : Fin N) :=
        cycleOrderedProd (fun i => a σ r col i * x (orb σ r i) col)
      let bad := Finset.univ.filter (fun p : Q × (Fin h → Fin N → Equiv.Perm (Fin 3)) =>
        ∃ r : Fin h, (∀ col, orderOf (ret p.1 p.2 r col) ≠ 3) ∨ (∀ col, ret p.1 p.2 r col ≠ 1))
      (bad.card : ℝ) / ((Fintype.card Q : ℝ) * ((6 ^ N) ^ h : ℝ)) ≤
        (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) := by
    intro ret bad
    have hbad_eq : bad = Finset.univ.filter (fun p : Q × (Fin h → Fin N → Equiv.Perm (Fin 3)) =>
        ∃ r : Fin h,
          (∀ col, orderOf (finOrderedProd (fun i => a p.1 r col i * p.2 (orb p.1 r i) col)) ≠ 3) ∨
          (∀ col, finOrderedProd (fun i => a p.1 r col i * p.2 (orb p.1 r i) col) ≠ 1)) := by
      ext p; simp [bad, ret, hprod_eq]
    rw [hbad_eq]
    exact galois_full_group_cycle_failure_fraction_le h N f orb horb_inj a
  intro δ hδ
  filter_upwards [hcheb δ hδ] with M hM
  have hcertT : ∀ (p : ℕ) (hp : Nat.Prime p), haveI := Fact.mk hp;
      (∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsCertifiedPlace S p ι) → p ∈ stronglyIrredPrimes S :=
    fun p hp hall => ⟨hp, fun ι =>
      letI : Fact p.Prime := ⟨hp⟩
      certified_implies_strongly_irred S p₀ ι₀ hconn ext p ι (hall ι)⟩
  have hsub_cnt : @primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ stronglyIrredPrimes S} (Classical.decPred _) M ≤
      @primeCountIn
        {p : ℕ | Nat.Prime p ∧ ¬ (∃ hp : Nat.Prime p, haveI := Fact.mk hp;
          ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsCertifiedPlace S p ι)}
        (Classical.decPred _) M := by
    unfold primeCountIn
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, hp.2.1, hp.2.1, ?_⟩
    rintro ⟨hp', hall⟩
    exact hp.2.2.2 (hcertT p hp' hall)
  have hdiv_le :
      (@primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ stronglyIrredPrimes S} (Classical.decPred _) M : ℝ) /
        (Nat.primeCounting M : ℝ) ≤
      (@primeCountIn
        {p : ℕ | Nat.Prime p ∧ ¬ (∃ hp : Nat.Prime p, haveI := Fact.mk hp;
          ∀ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, IsCertifiedPlace S p ι)}
        (Classical.decPred _) M : ℝ) / (Nat.primeCounting M : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub_cnt) (Nat.cast_nonneg _)
  linarith

/-! ## MAIN RESULT 1: Theorem E (§§12–14) -/

/-- **Theorem E (Parts 1, 2, and 2(a), stated directly on the already-restricted field `F` where
`S.member p₀ ι₀` has connected algebraic image, so `K = projectivePolyField S` and the regular
cubics `C_v` are formed over the connected field per `paper.tex` §12).**
Hypotheses: `S : CompatibleSystem6 F`, `(p₀, ι₀)` with connected algebraic image (`hconn`) and
irreducibility (`hirr₀`), and `ext : PublishedInputsThmE S p₀ ι₀`. -/
theorem theorem_E_parts_1_and_2 {F : Type*} [Field F] [NumberField F]
    (S : CompatibleSystem6 F)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hconn : HasConnectedImage (S.member p₀ ι₀))
    (hirr₀ : IsIrreducible (S.member p₀ ι₀))
    (ext : PublishedInputsThmE S p₀ ι₀) :
    -- Part 1: Symplectic case
    (IsSp6Derived (S.member p₀ ι₀) →
      HasNaturalPrimeDensity (stronglyIrredPrimes S) 1) ∧
    -- Part 2 (main): Orthogonal case given one irreducible regular cubic over K
    (IsSO6Derived (S.member p₀ ι₀) →
      (∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C) →
      HasNaturalPrimeDensity (stronglyIrredPrimes S) 1) ∧
    -- Part 2(a): Orthogonal case with split inner or outer local form tag yields an irreducible cubic
    (IsSO6Derived (S.member p₀ ι₀) →
      (ext.localForm p₀ ι₀ = .splitInnerA3 ∨ ext.localForm p₀ ι₀ = .outerA3) →
      ∃ C : Polynomial (projectivePolyField S), IsRegularCubicOverK S C ∧ Irreducible C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsp
    exact natural_density_one_of_positive_case S p₀ ι₀ hconn ext (Or.inl hsp)
  · intro hso hcub
    exact natural_density_one_of_positive_case S p₀ ι₀ hconn ext (Or.inr ⟨hso, hcub⟩)
  · intro _hso hlf
    have hlf' : ext.localForm p₀ ι₀ = .symplectic ∨
        ext.localForm p₀ ι₀ = .splitInnerA3 ∨ ext.localForm p₀ ι₀ = .outerA3 := Or.inr hlf
    have hadj : ∀ (r : Fin 6 → ℚ) (d : ℚ),
        (∑ i : Fin 6, ∑ j : Fin 6, if i ≤ j then r i * r j else 0) / d =
          ((∑ i : Fin 6, r i) ^ 2 - ∑ i : Fin 6, ∑ j : Fin 6, if i < j then r i * r j else 0) / d :=
      fun r d => (sym2_and_wedge2_trace_identities r d).1
    have ha3 : ∃ M : Matrix (Fin 3) (Fin 3) ℚ, IsUnit M.det ∧
        ∀ (b : Fin 3 → ℚ) (i : Fin 3), M.mulVec b i = b i - ∑ j : Fin 3, b j :=
      ⟨a3EigenMatrix ℚ, a3EigenMatrix_isUnit_det, a3EigenMatrix_mulVec⟩
    obtain ⟨C, hreg, hirr_loc⟩ :=
      ext.pink_schoeneberg_local_irred_cubic hconn hadj ha3 p₀ ι₀ hlf' hirr₀
    rcases hreg with ⟨v, hv_bad, hv_reg, hC_eq⟩
    have hmon_deg := regularCubic_monic_and_deg (S.goodPoly v)
    have hC_deg : C.natDegree = 3 := by
      have h1 : (C.map (projectivePolyField S).val.toRingHom).natDegree = 3 := by
        rw [hC_eq]; exact hmon_deg.2
      rwa [Polynomial.natDegree_map_eq_of_injective (projectivePolyField S).val.toRingHom.injective] at h1
    have hC_mon : C.Monic := by
      rw [Polynomial.Monic.def]
      have hlc : (projectivePolyField S).val.toRingHom C.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_map_of_injective (projectivePolyField S).val.toRingHom.injective,
            hC_eq, hmon_deg.1.leadingCoeff]
      exact (projectivePolyField S).val.toRingHom.injective (hlc.trans (map_one _).symm)
    exact ⟨C, ⟨v, hv_bad, hv_reg, hC_eq⟩,
      cubic_irreducible_of_map_irreducible (toLocalCompletion (coeffToPadic S p₀ ι₀))
        C hC_mon hC_deg hirr_loc⟩

/-- **Theorem E (Unconditional open-subgroup transport from preliminary finite restriction back
to the original base field `F₀`, `paper.tex` §12 remark after Theorem E):**
if the primes where every member of `S₀` is strongly irreducible on an open subgroup `H ≤ G_{F₀}`
have natural density `1`, then the primes where every member is strongly irreducible on `G_{F₀}`
also have natural density `1` (proved unconditionally with zero external inputs). -/
theorem theorem_E_open_subgroup_transport {F₀ : Type*} [Field F₀] [NumberField F₀]
    (S₀ : CompatibleSystem6 F₀) (H : Subgroup (AbsGal F₀)) (hH : IsOpen (H : Set (AbsGal F₀)))
    (hdens : HasNaturalPrimeDensity (stronglyIrredPrimesOn S₀ H) 1) :
    HasNaturalPrimeDensity (stronglyIrredPrimes S₀) 1 := by
  apply hasNaturalPrimeDensity_one_of_subset _ hdens
  rintro p ⟨hp, hall⟩
  refine ⟨hp, fun ι => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact strongly_irred_of_open_subgroup (S₀.member p ι) H hH (hall ι)

/-- **Theorem E (Part 2(b) under the inertia hypothesis on the already-restricted connected field `F`).**
Hypotheses: `W : WeaklyCompatibleSystem F 6` (carrying the full inertia hypothesis including
uniform unipotent bad inertia), `(p₀, ι₀)` with connected algebraic image (`hconn`) and
orthogonal derived action (`hso6`), `ext : PublishedInputsThmE (toCompatibleSystem6 W) p₀ ι₀`,
and `extI : PublishedInputsThmEInertia W ext.localForm`.
Whenever infinitely many rational primes have an irreducible member on `G_F`, the proof uses
`cyclic_div_alg_lattice_obstruction` and `extI.hui_large_inner_lattice` to rule out
`nonsplitInnerA3` at a sufficiently large irreducible place and exports the resulting
irreducible regular cubic over `K`. -/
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
  intro hinf
  obtain ⟨P₀, hhui⟩ := extI.hui_large_inner_lattice
  obtain ⟨p, hp, hpge, ι, hirr⟩ := hinf P₀
  have : Fact p.Prime := ⟨hp⟩
  have hlf_not_nonsplit : ext.localForm p ι ≠ .nonsplitInnerA3 := by
    intro hns
    obtain ⟨R, _, ϖ, e, hϖ_nu, he, hbot_or_top⟩ := hhui p hp hpge ι hirr hns
    have hobs := cyclic_div_alg_lattice_obstruction ϖ hϖ_nu e he
    rcases hbot_or_top with hb | ht
    · exact hobs.2.2.2.1 hb
    · exact hobs.2.2.2.2 ht
  have hlf_good : ext.localForm p ι = .symplectic ∨
      ext.localForm p ι = .splitInnerA3 ∨ ext.localForm p ι = .outerA3 := by
    cases h : ext.localForm p ι with
    | symplectic => exact Or.inl rfl
    | splitInnerA3 => exact Or.inr (Or.inl rfl)
    | outerA3 => exact Or.inr (Or.inr rfl)
    | nonsplitInnerA3 => exact absurd h hlf_not_nonsplit
  have hadj : ∀ (r : Fin 6 → ℚ) (d : ℚ),
      (∑ i : Fin 6, ∑ j : Fin 6, if i ≤ j then r i * r j else 0) / d =
        ((∑ i : Fin 6, r i) ^ 2 - ∑ i : Fin 6, ∑ j : Fin 6, if i < j then r i * r j else 0) / d :=
    fun r d => (sym2_and_wedge2_trace_identities r d).1
  have ha3 : ∃ M : Matrix (Fin 3) (Fin 3) ℚ, IsUnit M.det ∧
      ∀ (b : Fin 3 → ℚ) (i : Fin 3), M.mulVec b i = b i - ∑ j : Fin 3, b j :=
    ⟨a3EigenMatrix ℚ, a3EigenMatrix_isUnit_det, a3EigenMatrix_mulVec⟩
  obtain ⟨C, hreg, hirr_loc⟩ :=
    ext.pink_schoeneberg_local_irred_cubic hconn hadj ha3 p ι hlf_good hirr
  rcases hreg with ⟨v, hv_bad, hv_reg, hC_eq⟩
  have hmon_deg := regularCubic_monic_and_deg ((toCompatibleSystem6 W).goodPoly v)
  have hC_deg : C.natDegree = 3 := by
    have h1 : (C.map (projectivePolyField (toCompatibleSystem6 W)).val.toRingHom).natDegree = 3 := by
      rw [hC_eq]; exact hmon_deg.2
    rwa [Polynomial.natDegree_map_eq_of_injective
      (projectivePolyField (toCompatibleSystem6 W)).val.toRingHom.injective] at h1
  have hC_mon : C.Monic := by
    rw [Polynomial.Monic.def]
    have hlc : (projectivePolyField (toCompatibleSystem6 W)).val.toRingHom C.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_map_of_injective
            (projectivePolyField (toCompatibleSystem6 W)).val.toRingHom.injective,
          hC_eq, hmon_deg.1.leadingCoeff]
    exact (projectivePolyField (toCompatibleSystem6 W)).val.toRingHom.injective
      (hlc.trans (map_one _).symm)
  exact ⟨C, ⟨v, hv_bad, hv_reg, hC_eq⟩,
    cubic_irreducible_of_map_irreducible
      (toLocalCompletion (coeffToPadic (toCompatibleSystem6 W) p ι))
      C hC_mon hC_deg hirr_loc⟩

/-- **Theorem E (Part 3: residual irreducibility on `G_{F(ζ_ℓ)}` on a `RegularWeaklyCompatibleSystem F 6`,
without uniform unipotent bad inertia, on the already-restricted connected field `F`).**
Hypotheses: `W : RegularWeaklyCompatibleSystem F 6`, `(p₀, ι₀)` with connected algebraic image
(`hconn`), `ext : PublishedInputsThmE W.toCompatibleSystem6 p₀ ι₀`, and
`extR : PublishedInputsThmEResidual W`. -/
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
  intro hpos
  have hnat1 := natural_density_one_of_positive_case W.toCompatibleSystem6 p₀ ι₀ hconn ext hpos
  have hdir1 : HasDirichletPrimeDensity (stronglyIrredPrimes W.toCompatibleSystem6) 1 :=
    extR.natural_density_one_implies_dirichlet _ hnat1
  obtain ⟨D, hD1, hD_res⟩ := extR.blggt_prop_5_3_2
  have hpos_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), 0 < allPrimesZetaSum s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact allPrimesZetaSum_pos s hs
  have hinter : HasDirichletPrimeDensity
      (stronglyIrredPrimes W.toCompatibleSystem6 ∩ D) 1 :=
    hasDirichletPrimeDensity_one_inter _ D hdir1 hD1 allPrimesZetaSum_summable hpos_ev
  have hsub : stronglyIrredPrimes W.toCompatibleSystem6 ∩ D ⊆
      residuallyIrredCyclotomicPrimes W := by
    rintro ℓ ⟨⟨hℓ, hstrong⟩, hℓD⟩
    refine ⟨hℓ, fun ι => ?_⟩
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hirr : P102_1D.Galois.IsIrreducible (W.member ℓ ι) :=
      hstrong ι ⊤ isOpen_univ
    exact hD_res ℓ hℓ hℓD ι hirr
  have hbounds : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      primeZetaSum (stronglyIrredPrimes W.toCompatibleSystem6 ∩ D) s / allPrimesZetaSum s ≤
        primeZetaSum (residuallyIrredCyclotomicPrimes W) s / allPrimesZetaSum s ∧
      primeZetaSum (residuallyIrredCyclotomicPrimes W) s / allPrimesZetaSum s ≤ 1 := by
    classical
    filter_upwards [self_mem_nhdsWithin, hpos_ev] with s hs hpos_s
    have hsumm := allPrimesZetaSum_summable s hs
    have hind : ∀ T : Set ℕ,
        primeZetaSum T s =
          ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
            if p.1 ∈ T then (p.1 : ℝ) ^ (-s) else 0 := by
      intro T; unfold primeZetaSum
      let A := {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}
      let S_T : Set A := {p | p.1 ∈ T}
      let e : {p : ℕ // Nat.Prime p ∧ p ∈ T} ≃ S_T :=
        ⟨fun p => ⟨⟨p.1, p.2.1, trivial⟩, p.2.2⟩, fun q => ⟨q.1.1, q.1.2.1, q.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      calc ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ T}, (p.1 : ℝ) ^ (-s)
          = ∑' q : S_T, (q.1.1 : ℝ) ^ (-s) :=
              Equiv.tsum_eq e (fun q : S_T => (q.1.1 : ℝ) ^ (-s))
        _ = ∑' p : A, Set.indicator S_T (fun p : A => (p.1 : ℝ) ^ (-s)) p :=
              tsum_subtype S_T (fun p : A => (p.1 : ℝ) ^ (-s))
        _ = ∑' p : A, if p.1 ∈ T then (p.1 : ℝ) ^ (-s) else 0 := rfl
    have hsumm_ind : ∀ T : Set ℕ,
        Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} =>
          if p.1 ∈ T then (p.1 : ℝ) ^ (-s) else 0) := fun T =>
      Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs <;> [exact le_rfl; positivity]) hsumm
    have hle1 : primeZetaSum (stronglyIrredPrimes W.toCompatibleSystem6 ∩ D) s ≤
        primeZetaSum (residuallyIrredCyclotomicPrimes W) s := by
      rw [hind, hind]
      refine (hsumm_ind _).tsum_le_tsum (fun p => ?_) (hsumm_ind _)
      by_cases hp : p.1 ∈ stronglyIrredPrimes W.toCompatibleSystem6 ∩ D
      · simp [hp, hsub hp]
      · simp [hp]; split_ifs <;> positivity
    have hle2 : primeZetaSum (residuallyIrredCyclotomicPrimes W) s ≤ allPrimesZetaSum s := by
      rw [hind]
      exact (hsumm_ind _).tsum_le_tsum (fun p => by split_ifs <;> [exact le_rfl; positivity]) hsumm
    exact ⟨div_le_div_of_nonneg_right hle1 hpos_s.le, (div_le_one hpos_s).mpr hle2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-! ## MAIN RESULT 2: Theorem F (§15) -/

/-- **Theorem F (Spinor test dichotomy for `SL_2 ⊗ SO_3` over any number field `F`).**
Hypotheses: `W : WeaklyCompatibleSystem F 6` (with inertia hypothesis), finite Galois extension
`E / ℚ` receiving embeddings from `W.coeffNumberField` (`hcoeff_in_E`) and `F` (`hF_in_E`),
`(p₀, ι₀)` with `SL_2 ⊗ SO_3` derived action (`hsl2so3`), and `ext : PublishedInputsThmF (E := E) W p₀ ι₀`.
Either all but finitely many rational primes have every member strongly irreducible, OR
`irredSplitPrimes (E := E) W` has upper Dirichlet density `0` and every positive-lower-density
subset of completely split primes in `E` contains arbitrarily large primes where EVERY member
above `p` is reducible. -/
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
  classical
  by_cases hfin : Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
      ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}
  · exact Or.inl hfin
  · right
    let _ : Fintype (F →+* E) := inferInstance
    let idxAll : Finset (Finset (F →+* E)) := Finset.univ
    have hexp_bound : ∀ N : ℕ,
        UpperDirichletPrimeDensityLe (irredSplitPrimes (E := E) W)
          ((idxAll.card : ℝ) * (1 / 2 : ℝ) ^ N) := by
      intro N
      obtain ⟨p, hp, hodd, G, hfinG, hirr2, hirr3, hseq⟩ :=
        ext.goI_pink_odd_val_sequence hsl2so3 hcoeff_in_E hF_in_E hfin N
      have hneg1 : ∀ j : Fin N,
          ∃ a ∈ (commutator (G j)).map (G j).subtype,
            (a : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod (p j)))) = -1 := by
        intro j
        have := hp j
        have := hfinG j
        have hderiv := normal_ab_odd_subgroup_is_scalar_of_irred_and_adIrred
          (hodd j) (G j) (hirr2 j) (hirr3 j)
        exact commutator_contains_neg_one_of_feit_thompson (hodd j) (G j) hderiv.1
          (fun H _ => ext.feit_thompson (p j) H) hderiv.2
      have hcayley : ∀ j : Fin N, ∃ X : Matrix (Fin 2) (Fin 2) ℚ,
          X.trace = 0 ∧ X.det = -((p j : ℚ)) ∧ 1 + X.det ≠ 0 ∧
          let g := -(1 - X) * ((1 + X.det)⁻¹ • (1 - X))
          g.det = 1 ∧ 2 + g.trace = 4 * X.det / (1 + X.det) := by
        intro j
        have hw := split_odd_val_witness (p j : ℚ) 0
        simp only [pow_zero, one_smul, mul_zero, zero_add, pow_one] at hw
        have hp_gt1 : (1 : ℚ) < (p j : ℚ) := by
          have := (hp j).out.one_lt
          exact_mod_cast this
        have hden : 1 + (!![(0 : ℚ), 1; (p j : ℚ), 0]).det ≠ 0 := by
          rw [hw.2]; linarith
        have hc := cayley_transform_identity_15_3 !![(0 : ℚ), 1; (p j : ℚ), 0] hw.1 hden
        exact ⟨!![0, 1; (p j : ℚ), 0], hw.1, hw.2, hden, hc.2.2.1, hc.2.2.2⟩
      obtain ⟨f, τ_α, v, hfam, hdiag_f, hbelow_f, heven_α⟩ := hseq hneg1 hcayley
      obtain ⟨E_fin, Sq, hE_fin, hsub_Sq, hcheb_Sq⟩ :=
        ext.milne_reciprocity_and_chebotarev hsl2so3 hcoeff_in_E hF_in_E
          (fun g hg => so3_adjoint_trace_formula g hg) N f τ_α hfam
      have hSq_bound : ∀ I ∈ idxAll,
          UpperDirichletPrimeDensityLe (Sq I) ((1 / 2 : ℝ) ^ N) := by
        intro I _
        apply hcheb_Sq I
        let x_I : Fin N → Eˣ := fun j => f j * (∏ τ ∈ I, τ_α j τ)⁻¹
        have hprod_even : ∀ (i j : Fin N),
            Even (Multiplicative.toAdd (v j (∏ τ ∈ I, τ_α i τ)⁻¹)) := by
          intro i j
          rw [map_inv, map_prod, toAdd_inv, toAdd_prod]
          refine Even.neg ?_
          exact Finset.sum_induction (p := fun z : ℤ => Even z) _
            (fun _ _ ha hb => ha.add hb) Even.zero (fun τ _ => heven_α i j τ)
        have hdiag_x : ∀ j : Fin N, Odd (Multiplicative.toAdd (v j (x_I j))) := by
          intro j
          change Odd (Multiplicative.toAdd (v j (f j * (∏ τ ∈ I, τ_α j τ)⁻¹)))
          rw [map_mul, toAdd_mul]
          rcases hdiag_f j with ⟨a, ha⟩
          rcases hprod_even j j with ⟨b, hb⟩
          exact ⟨a + b, by omega⟩
        have hbelow_x : ∀ i j : Fin N, i < j → Even (Multiplicative.toAdd (v j (x_I i))) := by
          intro i j hij
          change Even (Multiplicative.toAdd (v j (f i * (∏ τ ∈ I, τ_α i τ)⁻¹)))
          rw [map_mul, toAdd_mul]
          exact (hbelow_f i j hij).add (hprod_even i j)
        exact f2_linear_independent_of_triangular_odd_val N x_I v hdiag_x hbelow_x
      have hsub_bi : irredSplitPrimes (E := E) W ⊆ (⋃ I ∈ idxAll, Sq I) ∪ E_fin := by
        intro q hq
        rcases hsub_Sq hq with hU | hE
        · left
          simp only [Set.mem_iUnion] at hU ⊢
          rcases hU with ⟨I, hqI⟩
          exact ⟨I, Finset.mem_univ I, hqI⟩
        · exact Or.inr hE
      exact upperDirichletPrimeDensityLe_biUnion idxAll Sq (irredSplitPrimes (E := E) W) E_fin
        ((1 / 2 : ℝ) ^ N) hE_fin hsub_bi hSq_bound
        allPrimesZetaSum_summable allPrimesZetaSum_tendsto_atTop
    have hzero : HasUpperDirichletPrimeDensityZero (irredSplitPrimes (E := E) W) :=
      dirichlet_density_zero_of_exp_bound (irredSplitPrimes (E := E) W)
        (idxAll.card : ℝ) (Nat.cast_nonneg _) hexp_bound
    refine ⟨hzero, fun S hS_split hS_pos M => ?_⟩
    obtain ⟨p, hpM, hp_prime, hpS, hp_not_irred⟩ :=
      exists_large_of_pos_lower_sub_upper_zero S (irredSplitPrimes (E := E) W)
        hS_pos hzero allPrimesZetaSum_summable allPrimesZetaSum_tendsto_atTop M
    refine ⟨p, hpM, hp_prime, hpS, fun hp' ι hirr => ?_⟩
    exact hp_not_irred ⟨hS_split p hpS, hp', ι, hirr⟩

/-! ## MAIN RESULT 3: Theorem G (§15, §16, and §§A.1–A.6) -/

/-- **Theorem G (Strong irreducibility of almost all members for `SL_2 ⊗ SO_3` over an imaginary
quadratic field, or over a CM field with equal auxiliary-plane weight gap).**
Hypotheses: `W : WeaklyCompatibleSystem F 6`, `G : AuxPlaneWeightGaps F W` (carrying the actual
determinant-1 auxiliary plane `B = G.auxPlane p ι` in `A ⊗ (1 ⊕ B)` with labelled Hodge–Tate
weights `{-(G.gap p ι τ), G.gap p ι τ}` and uniform bound `G.gap_bdd`), finite Galois `E / ℚ` receiving embeddings from
`W.coeffNumberField` (`hcoeff_in_E`) and `F` (`hF_in_E`), `(p₀, ι₀)` with `SL_2 ⊗ SO_3` derived
action (`hsl2so3`), `extF : PublishedInputsThmF (E := E) W p₀ ι₀`, and
`extG : PublishedInputsThmG (E := E) W G p₀ ι₀` (with `IsCMField F` stated explicitly in both
branches; the imaginary-quadratic branch drops the separate equal-gap assumption). -/
theorem theorem_G {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [IsGalois ℚ E]
    (W : WeaklyCompatibleSystem F 6) (G : AuxPlaneWeightGaps F W)
    (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
    (hsl2so3 : IsSL2TensorSO3Derived (W.member p₀ ι₀))
    (hcoeff_in_E : Nonempty (W.coeffNumberField →+* E))
    (hF_in_E : Nonempty (F →+* E))
    (extF : PublishedInputsThmF (E := E) W p₀ ι₀)
    (extG : PublishedInputsThmG (E := E) W G p₀ ι₀) :
    -- General CM field with equal weight gap on the auxiliary plane B
    (P102_1D.Automorphic.IsCMField F → HasEqualAuxPlaneWeightGap (E := E) W G →
      Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
        ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}) ∧
    -- Imaginary quadratic CM field (without a separate equal-gap assumption)
    (IsImaginaryQuadraticField F → P102_1D.Automorphic.IsCMField F →
      Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
        ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)}) := by
  have hcm : P102_1D.Automorphic.IsCMField F → HasEqualAuxPlaneWeightGap (E := E) W G →
      Set.Finite {p : ℕ | ∃ hp : Nat.Prime p, haveI := Fact.mk hp;
        ∃ ι : AlgebraicClosure ℚ_[p] ≃+* ℂ, ¬ IsStronglyIrreducible (W.member p ι)} := by
    intro hCM hgap
    rcases theorem_F W p₀ ι₀ hsl2so3 hcoeff_in_E hF_in_E extF with hfin | ⟨_, hsupply⟩
    · exact hfin
    · exfalso
      obtain ⟨B, hB⟩ := G.gap_bdd
      obtain ⟨P, hP, k, H_res, _hP_inc, hU, hL, hlift⟩ :=
        extG.bcgnt_preparatory_prime_sequence hCM hgap hsupply B hB
      obtain ⟨i, j, hij, hk_eq⟩ := pigeonhole_weight_list B (by simp) k
      have := hP i
      have := hP j
      have hSL_i : SLSubgroup (ZMod (P i)) 2 ≤ H_res i :=
        sl2_le_of_elementary_unipotents (H_res i) (hU i) (hL i)
      have hSL_j : SLSubgroup (ZMod (P j)) 2 ≤ H_res j :=
        sl2_le_of_elementary_unipotents (H_res j) (hU j) (hL j)
      let m := 2 * ((k i).val + 1)
      have hm_pos : 0 < m := by positivity
      have hLT := lubin_tate_tensor_exponents m hm_pos
      exact hlift i j hij hk_eq hSL_i hSL_j ⟨_, hLT⟩
        (fun β hord => residual_eigenvalues_distinct_at_p m β hord)
        (fun γ => residual_scalar_check_at_p m γ)
        (fun ζ α hζm hζp hαm => residual_eigenvalues_distinct_at_r m ζ α hζm hζp hαm)
        (fun γ => residual_scalar_check_at_r m γ)
  refine ⟨hcm, fun hIQ hCM => hcm hCM ?_⟩
  obtain ⟨P₀, hsign⟩ := extG.blggt_cor_4_5_2_tensor_induction hIQ
  refine ⟨P₀, fun p hp hpge hsplit ι hred τ₁ τ₂ => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hk1 : 0 < G.gap p ι τ₁ := G.gap_pos p ι τ₁ hred
  have hk2 : 0 < G.gap p ι τ₂ := G.gap_pos p ι τ₂ hred
  have hwt_inj := distinct_tensor_weights_of_ne_gaps (G.gap p ι τ₁) (G.gap p ι τ₂) hk1 hk2 hne
  have hpol := flip_preserves_sym_area_form ℤ
  obtain ⟨a, h, hdet_eq⟩ := hsign p hp hpge hsplit ι hred τ₁ τ₂ hwt_inj hpol
  have hflip : (flipMatrix ℤ).det = -1 := (flip_matrix_sq_and_det ℤ).2
  have hweil : ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ (4 * h)) = 1 :=
    real_weil_rank4_det_pos_one a h
  rw [hflip, hweil] at hdet_eq
  exact absurd hdet_eq (by decide)

/-! ## MAIN RESULT 4: Proposition A.1 (§A.8–§A.9) -/

/-- **Proposition A.1 (Application to partition `2 + 3` in rank five over an imaginary quadratic
field).**
Hypotheses: an imaginary quadratic field `F` (`hIQ`), a regular algebraic cuspidal automorphic
representation `(V₅, W₅)` of `GL_5(𝔸_F)` (`hcusp`, `hreg`), its attached regular weakly compatible
system `S₅ : RegularWeaklyCompatibleSystem F 5` (`hatt`) having a member of partition `{2, 3}`
(`hpart23`), and `ext : PublishedInputsPropA1 V₅ W₅ S₅`.
Conclusion:
1. After a common finite coefficient-field enlargement `E_coeff`, the planes `P₂` and
   complementary triples `P₃` form regular weakly compatible systems decomposing every member
   `S₅.member p ι ≃ P₂.member p ι ⊕ P₃.member p ι` into strongly irreducible summands, with
   `P_5 = P_2 * P_3` uniquely determining `P_3` as a monic degree-3 polynomial at every good place;
2. The planes `P₂` are automorphic over a common finite Galois CM extension `D / F`
   (`IsAutomorphicOverExt 2 P₂ V₂ W₂`);
3. After a common algebraic Hecke character twist `χ` (`IsAlgebraicHeckeTwist P₂ P₂_norm χ`),
   the normalized system `P₂_norm` has weights `{0, m}` (`m ≥ 1`) at both embeddings, is pure of
   weight `m` at every complex embedding of its coefficient field, and all its symmetric powers
   `Sym^k(P₂_norm)` are potentially automorphic over CM extensions Galois over `ℚ` (memberwise
   outside finite exceptional sets via `IsAttachedMember`; the `[BCGNT, Lemma 6.1.4]` purity
   upgrade to every place outside `P₂_norm.badPlaces` remains external). -/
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
  -- Step 1 (§A.8): prove equal weight gaps `m₁ = m₂` via tensor-induction flip det `-1 ≠ +1`!
  obtain ⟨h₁, h₂, m₁, m₂, hgap_S₅, hm₁, hm₂, hsign⟩ :=
    ext.lo_and_weight_gap_comparison hIQ hcusp hreg hatt hpart23
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have hneZ : (m₁ : ℤ) ≠ (m₂ : ℤ) := by exact_mod_cast hne
    have hwt_inj := rank5_distinct_sums_of_ne_gaps h₁ h₂ (m₁ : ℤ) (m₂ : ℤ)
      (by omega) (by omega) hneZ
    have hpol := flip_preserves_sym_area_form ℤ
    obtain ⟨a, h, hdet_eq⟩ := hsign hwt_inj hpol
    have hflip : (flipMatrix ℤ).det = -1 := (flip_matrix_sq_and_det ℤ).2
    have hweil : ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ (4 * h)) = 1 :=
      real_weil_rank4_det_pos_one a h
    rw [hflip, hweil] at hdet_eq
    exact absurd hdet_eq (by decide)
  -- Step 2 (§§A.7–A.8): explicit case split `m₁ = 1` (`[ACC]`) vs `m₁ ≥ 2` (`[BCGNT]` + Lubin–Tate)!
  have hbinary_lift :
      ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D) (_ : IsGalois F D)
        (V₂ W₂ : Submodule ℂ (AdelicGL D 2 → ℂ)),
        P102_1D.Automorphic.IsCMField D ∧
        IsCuspidalAutomorphicRep D 2 V₂ W₂ ∧
        IsRegularAlgebraic D 2 V₂ W₂ ∧
        IsPlaneAutomorphicRealization S₅ V₂ W₂ := by
    by_cases hm1 : m₁ = 1
    · exact ext.acc_gap_one_lift hIQ hcusp hreg hatt hpart23 h₁ h₂ m₁ m₂ hgap_S₅ hm_eq hm1
    · have hm2 : 2 ≤ m₁ := by omega
      have hLT := lubin_tate_tensor_exponents m₁ (by omega)
      exact ext.bcgnt_gap_ge_two_lift hIQ hcusp hreg hatt hpart23 h₁ h₂ m₁ m₂ hgap_S₅ hm_eq hm2 ⟨_, hLT⟩
  obtain ⟨D, hFD, hNFD, hAlg, hGal, V₂, W₂, hCM, hcusp2, hreg2, hreal2⟩ := hbinary_lift
  -- Step 3 (§A.9): cyclic Frobenius descent + `[BCGNT, Thm 7.2.1]` + unique degree-3 complement `P₃`!
  obtain ⟨P₂, P₃, P₂_norm, χ, E_coeff, hFE, hNFE, emb_E, j₅, j₂, j₃, j₂n,
    hj₅, hj₂, hj₃, hj₂n, hdecomp, haut2, htwist, hnorm, hpoly⟩ :=
    ext.ac_cyclic_descent_and_bcgnt_7_2_1 hatt hpart23 h₁ h₂ m₁ m₂ hgap_S₅ hm_eq hm₁
      D V₂ W₂ hCM hcusp2 hreg2 hreal2
  refine ⟨P₂, P₃, P₂_norm, χ, m₁, E_coeff, hFE, hNFE, emb_E, j₅, j₂, j₃, j₂n,
    D, hFD, hNFD, hAlg, hGal, V₂, W₂,
    hj₅, hj₂, hj₃, hj₂n, hdecomp, hCM, hcusp2, hreg2, haut2, htwist, hnorm, ?_⟩
  intro v hv5 hv2 hv3
  obtain ⟨h5m, h5d, h2m, h2d, hfac⟩ := hpoly v hv5 hv2 hv3
  have h5m' : ((S₅.goodPoly v).map S₅.coeffEmbed).Monic := h5m.map S₅.coeffEmbed
  have h5d' : ((S₅.goodPoly v).map S₅.coeffEmbed).natDegree = 5 := by
    rw [Polynomial.natDegree_map_eq_of_injective S₅.coeffEmbed.injective, h5d]
  have h2m' : ((P₂.goodPoly v).map P₂.coeffEmbed).Monic := h2m.map P₂.coeffEmbed
  have h2d' : ((P₂.goodPoly v).map P₂.coeffEmbed).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective P₂.coeffEmbed.injective, h2d]
  have h3 := rank5_complement_poly_unique
    ((S₅.goodPoly v).map S₅.coeffEmbed) ((P₂.goodPoly v).map P₂.coeffEmbed)
    ((P₃.goodPoly v).map P₃.coeffEmbed) ((P₃.goodPoly v).map P₃.coeffEmbed)
    h5m' h5d' h2m' h2d' hfac hfac
  refine ⟨hfac, h3.2.1, h3.2.2, fun Q hQ => ?_⟩
  exact (rank5_complement_poly_unique
    ((S₅.goodPoly v).map S₅.coeffEmbed) ((P₂.goodPoly v).map P₂.coeffEmbed)
    ((P₃.goodPoly v).map P₃.coeffEmbed) Q h5m' h5d' h2m' h2d' hfac hQ).1

end SympRank6.Paper
