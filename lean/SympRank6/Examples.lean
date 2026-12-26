-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Paper.Statements

@[expose] public section

/-!
# Concrete Algebraic & Group-Theoretic Examples for Paper 102-1D-B

Compiled concrete examples illustrating isolated algebraic, group-theoretic, and combinatorial
deductions proved in `SympRank6.Proofs.*` (note: these examples do not instantiate the ambient
compatible-system or external-input interface structures):
1. `example_regularCubic_over_Q`: reciprocal-paired degree-6 polynomial over `ℚ` satisfying
   `regularCubic_identity` and `regularCubic_roots_distinct` (roots `1, 6, 2, 3, -1, -6`);
2. `example_s4_pair_actions`: `S_4 → S_3` pair-partition action (`V_4` trivial, image of a 4-cycle has order 2);
3. `example_union_bound_h2`: union bound (14.1) for `h = 2` at `N = 7`;
4. `example_so3_adjoint_trace_and_cayley_p5`: unnumbered `sl_2(ℚ)` adjoint trace identity of
   §15.2 (`so3_adjoint_trace_formula`) and Cayley transform (15.3) at `p = 5`;
5. `example_flip_area_and_weights`: `4 × 4` flip determinant `-1`, symmetric area form
   invariance (`flip_preserves_sym_area_form`), and unequal-gap distinct tensor weights (§16.1);
6. `example_lubin_tate_m3`: Lubin–Tate tensor exponent bijection (`lubin_tate_tensor_exponents`)
   at `m = 3` (§A.6).
-/

noncomputable section

open Polynomial Matrix SympRank6
open SympRank6.CubicAlgebra SympRank6.LocalCubics SympRank6.DensityCounting
open SympRank6.SpinorTest SympRank6.TwoPrimeAndRank5

namespace SympRank6.Examples

/-- Example 1 (§12.2): Concrete paired degree-6 polynomial over `ℚ` with multiplier `d = 6` and
six distinct roots `1, 6, 2, 3, -1, -6` (`T = 5 ≠ 0`), verifying `regularCubic_identity` and
`regularCubic_roots_distinct`. -/
theorem example_regularCubic_over_Q :
    let P : Polynomial ℚ :=
      ((X - 1) * (X - C 6)) *
      ((X - C 2) * (X - C 3)) *
      ((X + 1) * (X + C 6))
    polyTrace P = 5 ∧
    bParam P = 6 / 25 ∧
    regularCubic P = (X - C (7 / 5)) * (X - 1) * (X + C (7 / 5)) ∧
    ((1 : ℚ) + 6 / 1) / 5 ≠ ((2 : ℚ) + 6 / 2) / 5 ∧
    ((1 : ℚ) + 6 / 1) / 5 ≠ ((-1 : ℚ) + 6 / (-1)) / 5 ∧
    ((2 : ℚ) + 6 / 2) / 5 ≠ ((-1 : ℚ) + 6 / (-1)) / 5 := by
  have h := regularCubic_identity (1 : ℚ) 2 (-1) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd := regularCubic_roots_distinct (1 : ℚ) 2 (-1) 6 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h.1, h.2.1, h.2.2.1, hd.1, hd.2.1, hd.2.2⟩

/-- Example 2 (§13.3): Concrete `S_4 → S_3` action on complementary pairs:
the Klein 4-group element `(0 1)(2 3)` lies in `ker(s4ToS3)`, while the image of the 4-cycle
`(0 1 2 3)` under `s4ToS3` is a transposition of order `2`. -/
theorem example_s4_pair_actions :
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∈ s4ToS3.ker ∧
    orderOf (s4ToS3 (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 2 3)) = 2 := by
  refine ⟨(klein4_trivial_on_pairs _).mpr (Or.inr (Or.inl rfl)), ?_⟩
  apply cycle4_acts_as_transposition_on_pairs
  rw [orderOf_eq_four_iff_isOrd4]
  decide

/-- Example 3 (§14.2): Concrete union bound (14.1) for `h = 2`: `N = 7` already gives
`2 * ((2/3)^7 + (5/6)^7) < 1`. -/
theorem example_union_bound_h2 :
    (2 : ℝ) * ((2 / 3 : ℝ) ^ 7 + (5 / 6 : ℝ) ^ 7) < 1 := by
  norm_num

/-- Example 4 (§15.2 & §15.3): Unnumbered `sl_2(ℚ)` adjoint trace identity on `g₀ = !![2, 1; 1, 1]`
and Cayley transform (15.3) at `p = 5` with `X = !![0, 1; 5, 0]`. -/
theorem example_so3_adjoint_trace_and_cayley_p5 :
    let g₀ : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 1]
    let X : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 5, 0]
    let g : Matrix (Fin 2) (Fin 2) ℚ := -(1 - X) * ((1 + X.det)⁻¹ • (1 - X))
    (adSL2Mat g₀).trace + 1 = g₀.trace ^ 2 / g₀.det ∧
    X.trace = 0 ∧ X.det = -5 ∧ g.det = 1 ∧ 2 + g.trace = 5 := by
  have hadj := so3_adjoint_trace_formula !![(2 : ℚ), 1; 1, 1] (by norm_num [Matrix.det_fin_two])
  have hw := split_odd_val_witness (5 : ℚ) 0
  simp only [pow_zero, one_smul, mul_zero, zero_add, pow_one] at hw
  have hc := cayley_transform_identity_15_3 (!![(0 : ℚ), 1; 5, 0]) hw.1 (by rw [hw.2]; norm_num)
  refine ⟨hadj, hw.1, hw.2, hc.2.2.1, ?_⟩
  rw [hc.2.2.2, hw.2]
  norm_num

/-- Example 5 (§16.1): Concrete flip determinant `-1`, symmetric area form invariance, and
unequal-gap distinct tensor weights at `k = 1, k' = 2`. -/
theorem example_flip_area_and_weights :
    (flipMatrix ℚ).det = -1 ∧
    (flipMatrix ℚ).transpose * symAreaForm ℚ * flipMatrix ℚ = symAreaForm ℚ ∧
    Function.Injective (![(1 : ℤ) + 2, 1 - 2, -1 + 2, -1 - 2] : Fin 4 → ℤ) :=
  ⟨(flip_matrix_sq_and_det ℚ).2, (flip_preserves_sym_area_form ℚ).2.2,
    distinct_tensor_weights_of_ne_gaps 1 2 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Example 6 (§A.6): Concrete Lubin–Tate tensor exponent bijection at `m = 3`. -/
theorem example_lubin_tate_m3 :
    ∃ e : Fin 2 × Fin 3 ≃ Fin (2 * 3), ∀ (a : Fin 2) (b : Fin 3),
      (3 * (1 - a.val) + (3 - 1 - b.val), 3 * a.val + b.val) =
        (2 * 3 - 1 - (e (a, b)).val, (e (a, b)).val) :=
  ⟨_, lubin_tate_tensor_exponents 3 (by decide)⟩

end SympRank6.Examples
