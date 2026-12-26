-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Section 16 & Appendix A Proofs: Parallel Weights on the Auxiliary Plane (Theorem G),
Two-Prime Potential Automorphy (§A.1–§A.6), and Partition `2 + 3` in Rank Five (Proposition A.1)

Genuine Lean proofs of Paper 102-1D-B §16 and Appendix A:
1. §16.1 (`flip_matrix_sq_and_det`, `flip_preserves_sym_area_form`,
   `distinct_tensor_weights_of_ne_gaps`, `real_weil_rank4_det_pos_one`):
   the flip on `V ⊗ V` (`dim V = 2`) has determinant `-1` and preserves the symmetric tensor
   product of two area pairings, unequal gaps `k ≠ k'` give 4 distinct weights `{±k ± k'}`,
   and the elementary sign identity `(-1)^a * (-1)^a * (-1)^(4h) = 1`.
2. §A.2 (`pigeonhole_weight_list`, `sl2_le_of_elementary_unipotents`):
   abstract pigeonhole lemma for repeated labels (the arithmetic selection of `(N, p, r)` with
   congruences and splitting remains external) and generation of `SL_2(F)` by its two elementary
   unipotent subgroups.
3. §A.3 (`diag_single_entry_det`, `rank_one_diff_no_common_invariant_subspace`):
   standalone diagonal determinant identity `det(diag(z, 1, ..., 1)) = z` and the rank-1
   difference irreducibility argument (`[Qi, Lemma 3.6]` step in §A.3).
4. §A.5 (`residual_eigenvalues_distinct_at_p`, `residual_scalar_check_at_p`,
   `residual_eigenvalues_distinct_at_r`, `residual_scalar_check_at_r`):
   conditional algebraic eigenvalue-distinctness and scalar determinant/product identities
   supporting §A.5 at `p` and `r` (actual Galois realization remains external).
5. §A.6 (`lubin_tate_tensor_exponents`): exact bijection showing
   `ρ_{2, m, 0} ⊗ ρ_{m, 1, 0}` has the `2m` exponent pairs `(2m - 1 - k, k)` of `ρ_{2m, 1, 0}`.
6. §A.8–§A.9 (`rank5_distinct_sums_of_ne_gaps`, `rank5_complement_poly_unique`):
   distinct weight sums for unequal rank-5 plane weight gaps (`m ≠ m'`) and uniqueness/monicity/
   degree-3 recovery of the complementary polynomial factor `P_5 = P_2 * P_3` (the algebraic
   twist normalization to `{0, m}` is supplied in `PublishedInputsPropA1`).
-/

noncomputable section

open Matrix Finset Polynomial

namespace SympRank6.TwoPrimeAndRank5

/-! ### 1. Section 16.1: Flip Determinant `-1`, Symmetric Area Pairing, and Weight Distinctness -/

/-- Section 16.1: the flip on the tensor of two planes is an involution of determinant `-1`. -/
theorem flip_matrix_sq_and_det (K : Type*) [CommRing K] :
    flipMatrix K * flipMatrix K = 1 ∧ (flipMatrix K).det = -1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flipMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  · have hZ : (flipMatrix ℤ).det = -1 := by decide
    have hmap : (Int.castRingHom K).mapMatrix (flipMatrix ℤ) = flipMatrix K := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flipMatrix]
    rw [← hmap, ← RingHom.map_det, hZ]
    simp

/-- Section 16.1: the tensor product of two alternating area pairings is symmetric, invertible
(`det = 1`), and preserved under the flip operator (`τ^T Q τ = Q`). -/
theorem flip_preserves_sym_area_form (K : Type*) [CommRing K] :
    (symAreaForm K).transpose = symAreaForm K ∧
    (symAreaForm K).det = 1 ∧
    (flipMatrix K).transpose * symAreaForm K * flipMatrix K = symAreaForm K := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [symAreaForm]
  · have hZ : (symAreaForm ℤ).det = 1 := by decide
    have hmap : (Int.castRingHom K).mapMatrix (symAreaForm ℤ) = symAreaForm K := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symAreaForm]
    rw [← hmap, ← RingHom.map_det, hZ]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flipMatrix, symAreaForm, Matrix.mul_apply, Fin.sum_univ_four]

/-- Section 16.1: if `k, k' : ℤ` are positive and distinct (`k ≠ k'`), then the four weights
`{k + k', k - k', -k + k', -k - k'}` of `B ⊗ B^c` are pairwise distinct. -/
theorem distinct_tensor_weights_of_ne_gaps (k k' : ℤ) (hk : 0 < k) (hk' : 0 < k') (hne : k ≠ k') :
    let w : Fin 4 → ℤ := ![k + k', k - k', -k + k', -k - k']
    Function.Injective w := by
  intro w i j hij
  fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> omega

/-- Elementary sign identity supporting §16.1: `(-1)^a * (-1)^a * (-1)^(4h) = +1`
(used against `det(flip) = -1` in the totally-real rank-4 sign comparison). -/
theorem real_weil_rank4_det_pos_one (a h : ℕ) :
    ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ (4 * h)) = 1 := by
  have h1 : ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2 : (-1 : ℤ) ^ (4 * h) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h1, h2, one_mul]

/-! ### 2. Appendix A.2: Pigeonhole Prime Selection & Elementary Generation of `SL_2(F)` -/

/-- Appendix A.2 abstract pigeonhole lemma: given a map from `Fin (M + 1)` to a finite type of
cardinality `≤ M`, there exist indices `i < j` with the same value (used to find a repeated
weight label; the arithmetic selection of `(N, p, r)` with splitting and congruences is external). -/
theorem pigeonhole_weight_list {α : Type*} [Fintype α] (M : ℕ) (hM : Fintype.card α ≤ M)
    (f : Fin (M + 1) → α) :
    ∃ i j : Fin (M + 1), i < j ∧ f i = f j := by
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hlt, hab⟩
  · exact ⟨b, a, hgt, hab.symm⟩

/-- Appendix A.2: any subgroup `H ≤ GL_2(K)` containing all upper and lower unipotent matrices
contains ALL of `SL_2(K)`! -/
theorem sl2_le_of_elementary_unipotents {K : Type*} [Field K]
    (H : Subgroup (GL (Fin 2) K))
    (hU : ∀ x : K, upperUnip x ∈ H)
    (hL : ∀ y : K, lowerUnip y ∈ H) :
    P102_1D.Monodromy.SLSubgroup K 2 ≤ H := by
  intro g hg
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h1 : g.val.det = 1 := congr_arg Units.val hg
    simpa [Matrix.det_fin_two] using h1
  let a := g.val 0 0; let b := g.val 0 1; let c := g.val 1 0; let d := g.val 1 1
  -- Helper: Weyl element `w = [[0, 1], [-1, 0]] = U(1) L(-1) U(1) ∈ H`
  have hw : (upperUnip (1 : K) * lowerUnip (-1 : K) * upperUnip (1 : K)) ∈ H :=
    H.mul_mem (H.mul_mem (hU 1) (hL (-1))) (hU 1)
  by_cases hc : c ≠ 0
  · have heq : g = upperUnip ((a - 1) / c) * lowerUnip c * upperUnip ((d - 1) / c) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperUnip, lowerUnip, Matrix.mul_apply, Fin.sum_univ_two]
      · change a = 1 + (a - 1) / c * c; field_simp [hc]; ring
      · change b = (1 + (a - 1) / c * c) * ((d - 1) / c) + (a - 1) / c
        field_simp [hc]; linear_combination -hdet
      · rfl
      · change d = c * ((d - 1) / c) + 1; field_simp [hc]; ring
    rw [heq]
    exact H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)
  · push Not at hc
    have had : a * d = 1 := by linear_combination hdet + b * hc
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
    let g' := lowerUnip (1 : K) * g
    have hg'_c : g'.val 1 0 = a := by
      simp [g', lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, a, c, hc]
    have hg'_a : g'.val 0 0 = a := by
      simp [g', lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, a]
    have hg'_b : g'.val 0 1 = b := by
      simp [g', lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, b]
    have hg'_d : g'.val 1 1 = b + d := by
      simp [g', lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, b, d]
    have hg'_eq : g' = upperUnip ((a - 1) / a) * lowerUnip a * upperUnip ((b + d - 1) / a) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperUnip, lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, hg'_a, hg'_b, hg'_c, hg'_d]
      · field_simp [ha]; ring
      · field_simp [ha]; linear_combination -had
      · field_simp [ha]; ring
    have hg'_mem : g' ∈ H := by
      rw [hg'_eq]
      exact H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)
    have hg_eq : g = (lowerUnip (1 : K))⁻¹ * g' := by simp [g']
    rw [hg_eq]
    exact H.mul_mem (H.inv_mem (hL 1)) hg'_mem

/-! ### 3. Appendix A.3: Unitary Determinant Obstruction & Rank-One Difference Irreducibility -/

/-- Standalone diagonal determinant identity supporting Appendix A.3:
for any `j : ℕ` and `z : K`, `diag(z, 1, ..., 1) ∈ M_{j+1}(K)` has determinant `z`. -/
theorem diag_single_entry_det {K : Type*} [CommRing K] (j : ℕ) (z : K) :
    (Matrix.diagonal (fun i : Fin (j + 1) => if i = 0 then z else (1 : K))).det = z := by
  rw [Matrix.det_diagonal]
  rw [Fin.prod_univ_succ]
  simp

/-- Appendix A.3 (`[Qi, Lemma 3.6]` step):
if two linear maps `A, B : V →ₗ[K] V` on a finite-dimensional space over an algebraically closed
field `K` have disjoint eigenvalues and `finrank (range (A - B)) ≤ 1`, then `A` and `B` have NO
common proper nonzero invariant subspace `W`! -/
theorem rank_one_diff_no_common_invariant_subspace.{u} {K V : Type u} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B : V →ₗ[K] V)
    (hdisj : ∀ μ : K, ∀ v w : V, v ≠ 0 → w ≠ 0 → A v = μ • v → B w = μ • w → False)
    (hrank : Module.finrank K (LinearMap.range (A - B)) ≤ 1)
    (W : Submodule K V) (hW_bot : W ≠ ⊥) (hW_top : W ≠ ⊤)
    (hWA : ∀ v ∈ W, A v ∈ W) (hWB : ∀ v ∈ W, B v ∈ W) :
    False := by
  by_cases hzeroW : ∀ v ∈ W, (A - B) v = 0
  · let AW : W →ₗ[K] W := A.restrict hWA
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_bot
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue AW
    obtain ⟨vW, hveig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv0 : vW.1 ≠ 0 := fun h => hveig.2 (Subtype.ext h)
    have hAv' : A vW.1 = μ • vW.1 := congr_arg Subtype.val hveig.apply_eq_smul
    have hBv' : B vW.1 = μ • vW.1 := by
      have hdiff := hzeroW vW.1 vW.2
      simp only [LinearMap.sub_apply, sub_eq_zero] at hdiff
      rw [← hdiff, hAv']
    exact hdisj μ vW.1 vW.1 hv0 hv0 hAv' hBv'
  · push Not at hzeroW
    obtain ⟨w₀, hw₀W, hne0⟩ := hzeroW
    have hmemW : (A - B) w₀ ∈ W := W.sub_mem (hWA w₀ hw₀W) (hWB w₀ hw₀W)
    have hrange_le : LinearMap.range (A - B) ≤ W := by
      have hspan_le : Submodule.span K {(A - B) w₀} ≤ LinearMap.range (A - B) := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨w₀, rfl⟩
      have hspan_dim : Module.finrank K (Submodule.span K {(A - B) w₀}) = 1 :=
        finrank_span_singleton hne0
      have hrange_eq : Submodule.span K {(A - B) w₀} = LinearMap.range (A - B) :=
        Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
      rw [← hrange_eq, Submodule.span_singleton_le_iff_mem]
      exact hmemW
    let QA : (V ⧸ W) →ₗ[K] (V ⧸ W) :=
      W.mapQ W A (fun v hv => hWA v hv)
    have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW_top
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue QA
    have hQA_not_inj : ¬ Function.Injective (QA - μ • (LinearMap.id : (V ⧸ W) →ₗ[K] (V ⧸ W))) := by
      intro hinj
      obtain ⟨q, hqeig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
      apply hqeig.2
      apply hinj
      simp [hqeig.apply_eq_smul]
    have hQA_not_surj : ¬ Function.Surjective (QA - μ • (LinearMap.id : (V ⧸ W) →ₗ[K] (V ⧸ W))) :=
      fun hsurj => hQA_not_inj ((LinearMap.injective_iff_surjective).mpr hsurj)
    -- Neither `A - μ • 1` nor `B - μ • 1` can be surjective on `V`, since both descend to `QA - μ • 1`!
    have hQB_eq : W.mapQ W B (fun v hv => hWB v hv) = QA := by
      apply Submodule.linearMap_qext
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, QA]
      rw [Submodule.Quotient.eq]
      have : B v - A v = -((A - B) v) := by simp
      rw [this]
      exact W.neg_mem (hrange_le ⟨v, rfl⟩)
    have hnot_surj_of : ∀ (T : V →ₗ[K] V) (hWT : ∀ v ∈ W, T v ∈ W),
        W.mapQ W T hWT = QA → ¬ Function.Surjective (T - μ • (LinearMap.id : V →ₗ[K] V)) := by
      intro T hWT hQT hsurj
      apply hQA_not_surj
      intro q
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W q
      obtain ⟨u, hu⟩ := hsurj v
      refine ⟨W.mkQ u, ?_⟩
      change QA (W.mkQ u) - μ • W.mkQ u = W.mkQ v
      rw [← hQT]
      change W.mkQ (T u) - μ • W.mkQ u = W.mkQ v
      rw [← map_smul, ← map_sub]
      exact congr_arg W.mkQ hu
    have hex_eig : ∀ (T : V →ₗ[K] V),
        ¬ Function.Surjective (T - μ • (LinearMap.id : V →ₗ[K] V)) →
        ∃ v : V, v ≠ 0 ∧ T v = μ • v := by
      intro T hns
      have hni : ¬ Function.Injective (T - μ • (LinearMap.id : V →ₗ[K] V)) :=
        fun hi => hns (LinearMap.injective_iff_surjective.mp hi)
      have hker : LinearMap.ker (T - μ • (LinearMap.id : V →ₗ[K] V)) ≠ ⊥ := by
        intro hbot
        exact hni (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      refine ⟨v, hv_ne, ?_⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hv_ker
      exact hv_ker
    obtain ⟨v, hv0, hAv⟩ := hex_eig A (hnot_surj_of A hWA rfl)
    obtain ⟨w, hw0, hBw⟩ := hex_eig B (hnot_surj_of B hWB hQB_eq)
    exact hdisj μ v w hv0 hw0 hAv hBw

/-! ### 4. Appendix A.5: Residual Decomposed Genericity and Scalar Checks at `p` and `r` -/

/-- Appendix A.5 (at `p`): if `α = β^2 ∈ Kˣ` has multiplicative order `≥ 2m` (i.e., `α^k ≠ 1` for
all `0 < k < 2m`), then the `2m` scaled tensor eigenvalues
`{β * α^(2j), β⁻¹ * α^(2j) : 0 ≤ j < m}` — which match the literal tensor eigenvalues of
`diag(β, β⁻¹) ⊗ Sym^{m-1}(diag(α, α⁻¹))` up to the common scalar `α^{-(m-1)}` (`paper.tex` §A.5)
and rescale by `β` to `α^(2j+1)` and `α^(2j)` — are ALL `2m` pairwise distinct! -/
theorem residual_eigenvalues_distinct_at_p {K : Type*} [Field K] (m : ℕ)
    (β : Kˣ) (hord : ∀ k : ℕ, 0 < k → k < 2 * m → (β ^ 2) ^ k ≠ 1) :
    let eig : Fin 2 × Fin m → Kˣ := fun ⟨i, j⟩ =>
      if i = 0 then β⁻¹ * (β ^ 2) ^ (2 * j.val) else β * (β ^ 2) ^ (2 * j.val)
    Function.Injective eig := by
  intro eig ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  -- Multiply both sides by `β`: `eig (0, j) * β = (β^2)^(2j)` and `eig (1, j) * β = (β^2)^(2j+1)`!
  have hpow : ∀ (i : Fin 2) (j : Fin m),
      eig (i, j) * β = (β ^ 2) ^ (2 * j.val + i.val) := by
    intro i j
    fin_cases i
    · change (β⁻¹ * (β ^ 2) ^ (2 * j.val)) * β = (β ^ 2) ^ (2 * j.val + 0)
      rw [add_zero, mul_right_comm, inv_mul_cancel, one_mul]
    · change (β * (β ^ 2) ^ (2 * j.val)) * β = (β ^ 2) ^ (2 * j.val + 1)
      apply Units.ext
      push_cast
      ring
  have h1 : (β ^ 2) ^ (2 * j₁.val + i₁.val) = (β ^ 2) ^ (2 * j₂.val + i₂.val) := by
    rw [← hpow i₁ j₁, ← hpow i₂ j₂, hEq]
  have hlt1 : 2 * j₁.val + i₁.val < 2 * m := by omega
  have hlt2 : 2 * j₂.val + i₂.val < 2 * m := by omega
  have heq_idx : 2 * j₁.val + i₁.val = 2 * j₂.val + i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (β ^ 2) ^ ((2 * j₂.val + i₂.val) - (2 * j₁.val + i₁.val)) = 1 := by
        have hadd : (2 * j₁.val + i₁.val) + ((2 * j₂.val + i₂.val) - (2 * j₁.val + i₁.val)) =
            2 * j₂.val + i₂.val := Nat.add_sub_cancel' hlt.le
        have hmul : (β ^ 2) ^ (2 * j₁.val + i₁.val) *
            (β ^ 2) ^ ((2 * j₂.val + i₂.val) - (2 * j₁.val + i₁.val)) =
            (β ^ 2) ^ (2 * j₁.val + i₁.val) * 1 := by
          rw [← pow_add, hadd, mul_one, h1]
        exact mul_left_cancel hmul
      exact hord _ (by omega) (by omega) hdiff
    · have hdiff : (β ^ 2) ^ ((2 * j₁.val + i₁.val) - (2 * j₂.val + i₂.val)) = 1 := by
        have hadd : (2 * j₂.val + i₂.val) + ((2 * j₁.val + i₁.val) - (2 * j₂.val + i₂.val)) =
            2 * j₁.val + i₁.val := Nat.add_sub_cancel' hgt.le
        have hmul : (β ^ 2) ^ (2 * j₂.val + i₂.val) *
            (β ^ 2) ^ ((2 * j₁.val + i₁.val) - (2 * j₂.val + i₂.val)) =
            (β ^ 2) ^ (2 * j₂.val + i₂.val) * 1 := by
          rw [← pow_add, hadd, mul_one, ← h1]
        exact mul_left_cancel hmul
      exact hord _ (by omega) (by omega) hdiff
  have hi : i₁ = i₂ := Fin.ext (by omega)
  have hj : j₁ = j₂ := Fin.ext (by omega)
  exact Prod.ext hi hj

/-- Appendix A.5 (scalar check at `p`):
for `γ ∈ K` (representing a generator of `𝔽_pˣ`), the scalars `γ^m I_2` and `γ^(m-1) I_m` have
determinants `γ^(2m)` and `γ^(m(m-1))` and satisfy the square identity
`(γ^(m-1))^2 = γ^(2(m-1))` (supporting the hermitian-multiplier check in §A.5; no hermitian
form or involution is formalized here). -/
theorem residual_scalar_check_at_p {K : Type*} [Field K] (m : ℕ) (γ : K) :
    ((γ ^ m) • (1 : Matrix (Fin 2) (Fin 2) K)).det = γ ^ (2 * m) ∧
    ((γ ^ (m - 1)) • (1 : Matrix (Fin m) (Fin m) K)).det = γ ^ (m * (m - 1)) ∧
    (γ ^ (m - 1)) * (γ ^ (m - 1)) = γ ^ (2 * (m - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul, mul_comm]
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul, mul_comm]
  · rw [← pow_add, two_mul]

/-- Appendix A.5 (at `r`): if `ζ` is a primitive `m`-th root of unity (`ζ^m = 1` and `ζ^k ≠ 1`
for `0 < k < m`) and `α^m ≠ 1`, then the `2m` eigenvalues `{ζ^j, α * ζ^j : 0 ≤ j < m}` are
pairwise distinct! -/
theorem residual_eigenvalues_distinct_at_r {K : Type*} [Field K] (m : ℕ)
    (ζ α : Kˣ) (hζm : ζ ^ m = 1) (hζ_prim : ∀ k : ℕ, 0 < k → k < m → ζ ^ k ≠ 1)
    (hαm : α ^ m ≠ 1) :
    let eig : Fin 2 × Fin m → Kˣ := fun ⟨i, j⟩ =>
      if i = 0 then ζ ^ j.val else α * ζ ^ j.val
    Function.Injective eig := by
  intro eig ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have hj_inj : ∀ a b : Fin m, ζ ^ a.val = ζ ^ b.val → a = b := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd : ζ ^ (b.val - a.val) = 1 := by
        have hadd : a.val + (b.val - a.val) = b.val := Nat.add_sub_cancel' hlt.le
        have hmul : ζ ^ a.val * ζ ^ (b.val - a.val) = ζ ^ a.val * 1 := by
          rw [← pow_add, hadd, mul_one, hab]
        exact mul_left_cancel hmul
      exact hζ_prim _ (by omega) (by omega) hd
    · have hd : ζ ^ (a.val - b.val) = 1 := by
        have hadd : b.val + (a.val - b.val) = a.val := Nat.add_sub_cancel' hgt.le
        have hmul : ζ ^ b.val * ζ ^ (a.val - b.val) = ζ ^ b.val * 1 := by
          rw [← pow_add, hadd, mul_one, ← hab]
        exact mul_left_cancel hmul
      exact hζ_prim _ (by omega) (by omega) hd
  fin_cases i₁ <;> fin_cases i₂
  · change ζ ^ j₁.val = ζ ^ j₂.val at hEq
    exact Prod.ext rfl (hj_inj j₁ j₂ hEq)
  · exfalso
    change ζ ^ j₁.val = α * ζ ^ j₂.val at hEq
    have hpow := congr_arg (· ^ m) hEq
    rw [mul_pow, ← pow_mul, mul_comm j₁.val m, pow_mul, hζm, one_pow,
        ← pow_mul, mul_comm j₂.val m, pow_mul, hζm, one_pow, mul_one] at hpow
    exact hαm hpow.symm
  · exfalso
    change α * ζ ^ j₁.val = ζ ^ j₂.val at hEq
    have hpow := congr_arg (· ^ m) hEq
    rw [mul_pow, ← pow_mul, mul_comm j₁.val m, pow_mul, hζm, one_pow,
        ← pow_mul, mul_comm j₂.val m, pow_mul, hζm, one_pow, mul_one] at hpow
    exact hαm hpow
  · change α * ζ ^ j₁.val = α * ζ ^ j₂.val at hEq
    exact Prod.ext rfl (hj_inj j₁ j₂ (mul_left_cancel hEq))

/-- Elementary product and determinant identity supporting Appendix A.5 (scalar check at `r`):
for any `γ : Kˣ` and `m : ℕ`, `∏_{j < m} ((γ^2)⁻¹)^j = (γ⁻¹)^(m(m-1))` and
`det((γ⁻¹)^(m^2) • I_2) = (γ⁻¹)^(2m^2)`. -/
theorem residual_scalar_check_at_r {K : Type*} [Field K] (m : ℕ) (γ : Kˣ) :
    (∏ j : Fin m, (((γ : K) ^ 2)⁻¹) ^ j.val) = ((γ : K)⁻¹) ^ (m * (m - 1)) ∧
    (((γ : K)⁻¹ ^ (m ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) K)).det =
      ((γ : K)⁻¹) ^ (2 * m ^ 2) := by
  constructor
  · have hprod : (∏ j : Fin m, (((γ : K) ^ 2)⁻¹) ^ j.val) =
        ((γ : K)⁻¹) ^ (∑ j : Fin m, 2 * j.val) := by
      calc (∏ j : Fin m, (((γ : K) ^ 2)⁻¹) ^ j.val)
          = ∏ j : Fin m, ((γ : K)⁻¹) ^ (2 * j.val) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← inv_pow, ← pow_mul]
        _ = ((γ : K)⁻¹) ^ (∑ j : Fin m, 2 * j.val) := by
              rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    congr 1
    have hsum : ∀ n : ℕ, (∑ j : Fin n, 2 * j.val) = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        cases k with
        | zero => simp
        | succ t => simp [Nat.mul_succ, Nat.succ_mul]; ring
    exact hsum m
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul, mul_comm]

/-! ### 5. Appendix A.6: Lubin–Tate Tensor Exponent Bijection `ρ_{2,m,0} ⊗ ρ_{m,1,0} ≃ ρ_{2m,1,0}` -/

/-- Appendix A.6: the `2m` pairs of Lubin–Tate character exponents obtained by tensoring
`ρ_{2, m, 0}` (`(m(1 - i), m i)` for `i ∈ Fin 2`) with `ρ_{m, 1, 0}` (`(m - 1 - j, j)` for
`j ∈ Fin m`) are in exact bijection with the `2m` exponent pairs `(2m - 1 - k, k)` (`k ∈ Fin (2m)`)
of `ρ_{2m, 1, 0}`! -/
theorem lubin_tate_tensor_exponents (m : ℕ) (hm : 0 < m) :
    let e : Fin 2 × Fin m ≃ Fin (2 * m) :=
      { toFun := fun ⟨i, j⟩ => ⟨m * i.val + j.val, by
          have hi : i.val ≤ 1 := Nat.lt_succ_iff.mp i.isLt
          have hj : j.val < m := j.isLt
          nlinarith⟩
        invFun := fun k => (⟨k.val / m, by
          rw [Nat.div_lt_iff_lt_mul hm]
          simpa [mul_comm] using k.isLt⟩, ⟨k.val % m, Nat.mod_lt _ hm⟩)
        left_inv := fun ⟨i, j⟩ => by
          ext
          · dsimp; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
          · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun k => by
          ext; dsimp; exact Nat.div_add_mod k.val m }
    ∀ (i : Fin 2) (j : Fin m),
      (m * (1 - i.val) + (m - 1 - j.val), m * i.val + j.val) =
        (2 * m - 1 - (e (i, j)).val, (e (i, j)).val) := by
  intro e i j
  have hi : i.val ≤ 1 := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val < m := j.isLt
  ext
  · dsimp [e]
    fin_cases i <;> simp <;> omega
  · rfl

/-! ### 6. Appendix A.8–A.9: Rank-Five Partition `2 + 3` Weight Gaps & Polynomial Complement -/

/-- Appendix A.8: if the two embeddings of an imaginary quadratic field have plane weights
`{h, h + m}` and `{h', h' + m'}` with `0 < m`, `0 < m'`, and `m ≠ m'`, then the four pairwise
tensor-induction weights `{h + h', h + h' + m', h + h' + m, h + h' + m + m'}` are pairwise
distinct (leading to the same totally-real rank-4 sign contradiction as §16.1, forcing `m = m'`). -/
theorem rank5_distinct_sums_of_ne_gaps (h h' m m' : ℤ) (hm : 0 < m) (hm' : 0 < m') (hne : m ≠ m') :
    let w : Fin 4 → ℤ := ![h + h', h + h' + m', h + h' + m, h + h' + m + m']
    Function.Injective w := by
  intro w i j hij
  fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> omega

/-- Appendix A.9: polynomial division recovery of the complementary triple polynomial `P_3`:
if `P_5 = P_2 * P_3` and `P_5 = P_2 * P_3'` with `P_2` monic (hence nonzero), then `P_3 = P_3'`,
and if `P_5` is also monic with `deg P_5 = 5` and `deg P_2 = 2`, then `P_3` is monic of degree `3`. -/
theorem rank5_complement_poly_unique {K : Type*} [Field K]
    (P₅ P₂ P₃ P₃' : Polynomial K)
    (hP₅_monic : P₅.Monic) (hP₅_deg : P₅.natDegree = 5)
    (hP₂_monic : P₂.Monic) (hP₂_deg : P₂.natDegree = 2)
    (hfac : P₅ = P₂ * P₃) (hfac' : P₅ = P₂ * P₃') :
    P₃ = P₃' ∧ P₃.Monic ∧ P₃.natDegree = 3 := by
  have hP₂_ne : P₂ ≠ 0 := hP₂_monic.ne_zero
  have hP₃_ne : P₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hP₅_monic.ne_zero hfac
  have heq : P₃ = P₃' := mul_left_cancel₀ hP₂_ne (hfac.symm.trans hfac')
  have hmon : P₃.Monic := by
    rw [Polynomial.Monic.def]
    have hlc := congr_arg Polynomial.leadingCoeff hfac
    rw [hP₅_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP₂_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hdeg : P₃.natDegree = 3 := by
    have hd := congr_arg Polynomial.natDegree hfac
    rw [hP₅_deg, Polynomial.natDegree_mul hP₂_ne hP₃_ne, hP₂_deg] at hd
    omega
  exact ⟨heq, hmon, hdeg⟩

end SympRank6.TwoPrimeAndRank5
