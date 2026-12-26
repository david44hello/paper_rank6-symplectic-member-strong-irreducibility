-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Minpoly.Basic

@[expose] public section

/-!
# Section 12 Proofs: Possible Blocks, Regular Cubic Identity (12.2), and Certification Criterion

Genuine Lean proofs of Paper 102-1D-B §12:
1. §12.1 (`zero_sum_weights_is_opposite_pairs`, `opposite_pairs_even_card`,
   `even_partitions_of_six`): any zero-sum subset of `{±e_1, ±e_2, ±e_3}` is a union of opposite
   pairs, hence has even cardinality `2j`, and the only proper even partitions of 6 are `{2, 4}`
   and `{2, 2, 2}`.
2. §12.1 (`strongly_irred_of_open_subgroup`): strong irreducibility on an open subgroup `H ≤ G_F`
   implies strong irreducibility on `G_F` (the remark after Theorem E).
3. §12.2 (`regularCubic_identity`, `regularCubic_roots_distinct`):
   given an explicit reciprocal-pair presentation `{r_i, d / r_i}` with six pairwise distinct
   nonzero roots and nonzero trace sum `T ≠ 0`, the exact polynomial identity (12.2)
   `P^*(X) = ∏ (X^2 - s_i X + b_v)` recovering `C_v(Y) = ∏ (Y - s_i)` and distinctness of the
   three sums `s_i` (the paper's torus pairing and general descent remain external).
4. §12.3 (`equal_block_scalars_of_linearIndependent`, `not_irreducible_cubic_of_root`,
   `certified_rules_out_2_2_2`, `galois_transitive_on_irred_cubic_roots`):
   linear independence of block trace functionals forces equal block scalars; a degree-3
   polynomial with a `k`-rational root is reducible (used with the `2+4` root supplied by
   `PublishedInputsThmE`); and given the simultaneous permutation homomorphism `ψ`, partition
   `2+2+2` cannot have both an irreducible and a completely split regular cubic over `k`.
-/

noncomputable section

open Polynomial Finset P102_1D.Galois

namespace SympRank6.CubicAlgebra

/-! ### 1. Section 12.1: Weight Subsets, Even Partitions of 6, and Restriction -/

/-- Any subset `S ⊆ Fin 6` of the standard `Sp_6`/`SO_6` weights `{±e_1, ±e_2, ±e_3}` whose
vector sum is `0` must consist of opposite pairs `{j, j+3}` (§12.1). -/
theorem zero_sum_weights_is_opposite_pairs (S : Finset (Fin 6))
    (hsum : ∀ j : Fin 3, ∑ i ∈ S, stdSixWeight i j = 0) :
    IsUnionOfOppositePairs S := by
  intro j
  have hj := hsum j
  let p : Fin 6 := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  let q : Fin 6 := ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩
  have hval : ∀ i : Fin 6, stdSixWeight i j =
      (if i = p then (1 : ℤ) else 0) + (if i = q then (-1 : ℤ) else 0) := by
    intro i
    fin_cases j <;> fin_cases i <;> decide
  simp_rw [hval] at hj
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hj
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S
  · exact ⟨fun _ => hq, fun _ => hp⟩
  · simp [hp, hq] at hj
  · simp [hp, hq] at hj
  · exact ⟨fun h => absurd h hp, fun h => absurd h hq⟩

/-- A union of opposite pairs in `Fin 6` has even cardinality `2 * j` (§12.1). -/
theorem opposite_pairs_even_card (S : Finset (Fin 6))
    (hS : IsUnionOfOppositePairs S) : Even S.card := by
  let posSet : Finset (Fin 3) :=
    Finset.univ.filter fun j => (⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ : Fin 6) ∈ S
  have hcard : S.card = 2 * posSet.card := by
    let f : Fin 3 ↪ Fin 6 :=
      ⟨fun j => ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩,
       fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
    let g : Fin 3 ↪ Fin 6 :=
      ⟨fun j => ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩,
       fun a b h => Fin.ext (by
         have h' : a.val + 3 = b.val + 3 := congr_arg Fin.val h
         omega)⟩
    have hdisj : Disjoint (posSet.map f) (posSet.map g) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, _, hEq⟩
      have h' : b.val + 3 = a.val := congr_arg Fin.val hEq
      omega
    have hunion : S = posSet.map f ∪ posSet.map g := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        posSet]
      by_cases hx : x.val < 3
      · constructor
        · intro hxS
          left
          refine ⟨⟨x.val, hx⟩, hxS, Fin.ext rfl⟩
        · rintro (⟨a, ha, hEq⟩ | ⟨a, _, hEq⟩)
          · have hfa : f a = x := hEq
            have ha' : (⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ : Fin 6) ∈ S := ha
            exact hfa ▸ ha'
          · have h' : a.val + 3 = x.val := congr_arg Fin.val hEq
            omega
      · have hx3 : x.val - 3 < 3 := by omega
        let j : Fin 3 := ⟨x.val - 3, hx3⟩
        have hxq : g j = x := by apply Fin.ext; change (x.val - 3) + 3 = x.val; omega
        constructor
        · intro hxS
          right
          have hxj : (⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩ : Fin 6) = x := hxq
          refine ⟨j, (hS j).mpr (hxj.symm ▸ hxS), hxq⟩
        · rintro (⟨a, _, hEq⟩ | ⟨a, ha, hEq⟩)
          · have h' : a.val = x.val := congr_arg Fin.val hEq
            omega
          · have hga : g a = x := hEq
            exact hga ▸ (hS a).mp ha
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, two_mul]
  exact ⟨posSet.card, by omega⟩

/-- The only partitions of `6` into positive even integers are `{6}`, `{2, 4}`, and `{2, 2, 2}`
(§12.1: "the possible proper partitions are `2 + 4` and `2 + 2 + 2`"). -/
theorem even_partitions_of_six (P : Multiset ℕ)
    (hpos : ∀ d ∈ P, 0 < d) (heven : ∀ d ∈ P, Even d) (hsum : P.sum = 6) :
    P = {6} ∨ P = {2, 4} ∨ P = {2, 2, 2} := by
  have hge2 : ∀ d ∈ P, 2 ≤ d := by
    intro d hd
    rcases heven d hd with ⟨k, hk⟩
    have hp := hpos d hd
    omega
  have hle6 : ∀ d ∈ P, d ≤ 6 := by
    intro d hd
    have := Multiset.le_sum_of_mem hd
    omega
  have hvals : ∀ d ∈ P, d = 2 ∨ d = 4 ∨ d = 6 := by
    intro d hd
    rcases heven d hd with ⟨k, hk⟩
    have h1 := hge2 d hd
    have h2 := hle6 d hd
    omega
  by_cases h6 : 6 ∈ P
  · left
    obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem h6
    have hQ0 : Q.sum = 0 := by simp at hsum; omega
    have hQempty : Q = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hxpos := hpos x (Multiset.mem_cons_of_mem hx)
      have hxle := Multiset.le_sum_of_mem hx
      omega
    simp [hQempty]
  · by_cases h4 : 4 ∈ P
    · right; left
      obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem h4
      have hQsum : Q.sum = 2 := by simp at hsum; omega
      have hQne : Q ≠ 0 := by
        intro h0; simp [h0] at hQsum
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hQne
      have hxge : 2 ≤ x := hge2 x (Multiset.mem_cons_of_mem hx)
      have hxle : x ≤ 2 := by
        have := Multiset.le_sum_of_mem hx
        omega
      have hx2 : x = 2 := by omega
      subst hx2
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hx
      have hR0 : R.sum = 0 := by simp at hQsum; omega
      have hRempty : R = 0 := by
        by_contra hne
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
        have hypos := hpos y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
        have hyle := Multiset.le_sum_of_mem hy
        omega
      rw [hRempty]
      ext z
      by_cases hz2 : z = 2 <;> by_cases hz4 : z = 4 <;> simp [hz2, hz4]
    · right; right
      have hall2 : ∀ d ∈ P, d = 2 := by
        intro d hd
        rcases hvals d hd with rfl | rfl | rfl
        · rfl
        · exact absurd hd h4
        · exact absurd hd h6
      have hcard : P.card = 3 := by
        have hPsum : P.sum = P.card * 2 := by
          conv_lhs => rw [Multiset.eq_replicate.mpr ⟨rfl, hall2⟩]
          rw [Multiset.sum_replicate, smul_eq_mul]
        omega
      have hrep := Multiset.eq_replicate.mpr ⟨hcard, hall2⟩
      rw [hrep]
      ext z
      by_cases hz : z = 2 <;> simp [hz]

/-- Remark after Theorem E: strong irreducibility on an open subgroup `H ≤ G_F` implies strong
irreducibility on the full group `G_F`. -/
theorem strongly_irred_of_open_subgroup {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) (hH : IsOpen (H : Set (AbsGal F)))
    (hstrong : IsStronglyIrreducibleOn ρ H) :
    IsStronglyIrreducible ρ := by
  intro U hU
  have hUH_open : IsOpen ((U ⊓ H : Subgroup (AbsGal F)) : Set (AbsGal F)) :=
    hU.inter hH
  have hirr := hstrong (U ⊓ H) inf_le_right hUH_open
  refine ⟨hirr.1, fun W hW => ?_⟩
  exact hirr.2 W (fun g hg v hv => hW g hg.1 v hv)

/-! ### 2. Section 12.2: The Regular Cubic Identity (12.2) and Separability -/

/-- Exact algebraic identity (12.2): if `P(X) = ∏_{i=1}^3 (X - r_i)(X - d / r_i)` has nonzero
trace `T = ∑ (r_i + d / r_i)` and nonzero `d`, then with `b_v = d / T^2` and
`s_i = (r_i + d / r_i) / T`:
1. `polyTrace P = T`,
2. `bParam P = d / T^2`,
3. `regularCubic P = (Y - s_1)(Y - s_2)(Y - s_3)`,
4. `P^*(X) = (X^2 - s_1 X + b_v)(X^2 - s_2 X + b_v)(X^2 - s_3 X + b_v)`. -/
theorem regularCubic_identity {M : Type*} [Field M]
    (r₁ r₂ r₃ d : M) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hd : d ≠ 0)
    (hT : (r₁ + d / r₁) + (r₂ + d / r₂) + (r₃ + d / r₃) ≠ 0) :
    let P : Polynomial M :=
      ((X - C r₁) * (X - C (d / r₁))) *
      ((X - C r₂) * (X - C (d / r₂))) *
      ((X - C r₃) * (X - C (d / r₃)))
    let T := (r₁ + d / r₁) + (r₂ + d / r₂) + (r₃ + d / r₃)
    let b := d / T ^ 2
    let s₁ := (r₁ + d / r₁) / T
    let s₂ := (r₂ + d / r₂) / T
    let s₃ := (r₃ + d / r₃) / T
    polyTrace P = T ∧
    bParam P = b ∧
    regularCubic P = (X - C s₁) * (X - C s₂) * (X - C s₃) ∧
    (X ^ 2 - C s₁ * X + C b) * (X ^ 2 - C s₂ * X + C b) * (X ^ 2 - C s₃ * X + C b) =
      ((X - C (r₁ / T)) * (X - C (d / (r₁ * T)))) *
      ((X - C (r₂ / T)) * (X - C (d / (r₂ * T)))) *
      ((X - C (r₃ / T)) * (X - C (d / (r₃ * T)))) := by
  intro P T b s₁ s₂ s₃
  let u₁ := r₁ + d / r₁
  let u₂ := r₂ + d / r₂
  let u₃ := r₃ + d / r₃
  have hquad : ∀ r : M, r ≠ 0 →
      (X - C r) * (X - C (d / r)) = X ^ 2 - C (r + d / r) * X + C d := by
    intro r hr
    have hmul : r * (d / r) = d := mul_div_cancel₀ d hr
    calc (X - C r) * (X - C (d / r))
        = X ^ 2 - (C r + C (d / r)) * X + C r * C (d / r) := by ring
      _ = X ^ 2 - C (r + d / r) * X + C (r * (d / r)) := by simp [map_add, map_mul]
      _ = X ^ 2 - C (r + d / r) * X + C d := by rw [hmul]
  have hP_fact : P = (X ^ 2 - C u₁ * X + C d) * (X ^ 2 - C u₂ * X + C d) *
      (X ^ 2 - C u₃ * X + C d) := by
    simp only [P, u₁, u₂, u₃, hquad r₁ hr₁, hquad r₂ hr₂, hquad r₃ hr₃]
  have hP_exp : P = X ^ 6 - C (u₁ + u₂ + u₃) * X ^ 5 +
      C (3 * d + u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * X ^ 4 -
      C (2 * d * (u₁ + u₂ + u₃) + u₁ * u₂ * u₃) * X ^ 3 +
      C (3 * d ^ 2 + d * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃)) * X ^ 2 -
      C (d ^ 2 * (u₁ + u₂ + u₃)) * X + C (d ^ 3) := by
    rw [hP_fact]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff0 : P.coeff 0 = d ^ 3 := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hcoeff1 : P.coeff 1 = -(d ^ 2 * T) := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num; simp [T, u₁, u₂, u₃]
  have hcoeff3 : P.coeff 3 = -(2 * d * T + u₁ * u₂ * u₃) := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num; simp [T, u₁, u₂, u₃]
  have hcoeff4 : P.coeff 4 = 3 * d + u₁ * u₂ + u₁ * u₃ + u₂ * u₃ := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hcoeff5 : P.coeff 5 = -T := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num; simp [T, u₁, u₂, u₃]
  have htr : polyTrace P = T := by
    simp [polyTrace, elemSymCoeff, hcoeff5]
  have ha5 : elemSymCoeff P 5 = d ^ 2 * T := by
    simp [elemSymCoeff, hcoeff1]; ring
  have ha6 : elemSymCoeff P 6 = d ^ 3 := by
    simp [elemSymCoeff, hcoeff0]; ring
  have ha2 : elemSymCoeff P 2 = 3 * d + u₁ * u₂ + u₁ * u₃ + u₂ * u₃ := by
    simp [elemSymCoeff, hcoeff4]
  have ha3 : elemSymCoeff P 3 = 2 * d * T + u₁ * u₂ * u₃ := by
    simp [elemSymCoeff, hcoeff3]; ring
  have hb : bParam P = b := by
    simp only [bParam, ha6, htr, ha5, b]
    field_simp [hd, hT]
  refine ⟨htr, hb, ?_, ?_⟩
  · have hs_sum : s₁ + s₂ + s₃ = 1 := by
      simp only [s₁, s₂, s₃, T]
      rw [← add_div, ← add_div, div_self hT]
    have hs_e2 : s₁ * s₂ + s₁ * s₃ + s₂ * s₃ = normalizedCoeff P 2 - 3 * bParam P := by
      simp only [normalizedCoeff, ha2, htr, hb, b, s₁, s₂, s₃, u₁, u₂, u₃, T]
      field_simp [hT]
      ring
    have hs_e3 : s₁ * s₂ * s₃ = normalizedCoeff P 3 - 2 * bParam P := by
      simp only [normalizedCoeff, ha3, htr, hb, b, s₁, s₂, s₃, u₁, u₂, u₃, T]
      field_simp [hT]
      ring
    unfold regularCubic
    rw [← hs_e2, ← hs_e3]
    have hfac : (X - C s₁) * (X - C s₂) * (X - C s₃) =
        X ^ 3 - C (s₁ + s₂ + s₃) * X ^ 2 +
        C (s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * X - C (s₁ * s₂ * s₃) := by
      simp only [map_add, map_mul]
      ring
    rw [hfac, hs_sum, map_one, one_mul]
  · have hq' : ∀ r : M, r ≠ 0 →
        (X - C (r / T)) * (X - C (d / (r * T))) = X ^ 2 - C ((r + d / r) / T) * X + C b := by
      intro r hr
      have hsum : r / T + d / (r * T) = (r + d / r) / T := by field_simp [hr, hT]
      have hprod : (r / T) * (d / (r * T)) = b := by simp only [b]; field_simp [hr, hT]
      rw [← hsum, ← hprod]
      simp only [map_add, map_mul]
      ring
    rw [hq' r₁ hr₁, hq' r₂ hr₂, hq' r₃ hr₃]

/-- Separability calculation supporting §12.2: given an explicit reciprocal-pair presentation
`{r_i, d / r_i}` with six pairwise distinct roots and `T ≠ 0`, the three sums
`s_i = (r_i + d / r_i) / T` are pairwise distinct. -/
theorem regularCubic_roots_distinct {M : Type*} [Field M]
    (r₁ r₂ r₃ d T : M) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hT : T ≠ 0)
    (h12 : r₁ ≠ r₂) (h12' : r₁ ≠ d / r₂)
    (h13 : r₁ ≠ r₃) (h13' : r₁ ≠ d / r₃)
    (h23 : r₂ ≠ r₃) (h23' : r₂ ≠ d / r₃) :
    let s₁ := (r₁ + d / r₁) / T
    let s₂ := (r₂ + d / r₂) / T
    let s₃ := (r₃ + d / r₃) / T
    s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
  have hpair : ∀ x y : M, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ d / y →
      (x + d / x) / T ≠ (y + d / y) / T := by
    intro x y hx hy hne1 hne2 heq
    have heq' : x + d / x = y + d / y := by
      have := congr_arg (· * T) heq
      simpa [div_mul_cancel₀ _ hT] using this
    have hmul : (x - y) * (x * y - d) = 0 := by
      have h1 : (x + d / x) * (x * y) = (y + d / y) * (x * y) := congr_arg (· * (x * y)) heq'
      have hx1 : (x + d / x) * (x * y) = x ^ 2 * y + d * y := by field_simp [hx]
      have hy1 : (y + d / y) * (x * y) = x * y ^ 2 + d * x := by field_simp [hy]
      rw [hx1, hy1] at h1
      linear_combination h1
    rcases mul_eq_zero.mp hmul with hxy | hxyd
    · exact hne1 (sub_eq_zero.mp hxy)
    · exact hne2 (eq_div_of_mul_eq hy (sub_eq_zero.mp hxyd))
  exact ⟨hpair r₁ r₂ hr₁ hr₂ h12 h12', hpair r₁ r₃ hr₁ hr₃ h13 h13',
    hpair r₂ r₃ hr₂ hr₃ h23 h23'⟩

/-! ### 3. Section 12.3: Projective Comparison and the Certification Criterion -/

/-- Algebraic core of §12.3 (coset scalar equality):
if `t_1, ..., t_m : Γ₀ → K` are linearly independent functions over `K`, and scalars `c_j ∈ K`
and `α ∈ K` satisfy `∑ j, c_j * t_j(x) = α * ∑ j, t_j(x)` for all `x ∈ Γ₀`, then `c_j = α` for
every `j` (hence all block scalars `c_j(g)` are equal). -/
theorem equal_block_scalars_of_linearIndependent {Γ₀ K : Type*} [Field K] {m : ℕ}
    (t : Fin m → (Γ₀ → K))
    (hind : LinearIndependent K t)
    (c : Fin m → K) (α : K)
    (heq : ∀ x : Γ₀, ∑ j : Fin m, c j * t j x = α * ∑ j : Fin m, t j x) :
    ∀ j : Fin m, c j = α := by
  have hcomb : (∑ j : Fin m, (c j - α) • t j) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 := heq x
    rw [Finset.mul_sum] at h1
    calc
      ∑ j : Fin m, (c j - α) * t j x
          = ∑ j : Fin m, (c j * t j x - α * t j x) := by
              refine Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      _ = (∑ j : Fin m, c j * t j x) - ∑ j : Fin m, α * t j x := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr h1
  have hzero := Fintype.linearIndependent_iff.mp hind (fun j => c j - α) hcomb
  intro j
  exact sub_eq_zero.mp (hzero j)

/-- Section 12.3, partition `2 + 4` obstruction:
if a cubic `P ∈ k[Y]` has a root in `k`, then `P` is NOT irreducible over `k`.
(Used in `Statements.lean` together with the `K_u`-rational root supplied for partition `2 + 4`
by `PublishedInputsThmE.burnside_projective_comparison`.) -/
theorem not_irreducible_cubic_of_root {k : Type*} [Field k] (P : Polynomial k)
    (hdeg : P.natDegree = 3) (s : k) (hroot : P.eval s = 0) :
    ¬ Irreducible P := by
  intro hirr
  have hdvd : (X - Polynomial.C s) ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hu1 | hu2
  · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [Polynomial.natDegree_X_sub_C] at hdeg1
    exact absurd hdeg1 (by decide)
  · have hdegQ := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hQne : Q ≠ 0 := hu2.ne_zero
    have h1ne : (X - Polynomial.C s : Polynomial k) ≠ 0 := Polynomial.X_sub_C_ne_zero s
    have hsum := Polynomial.natDegree_mul h1ne hQne
    rw [← hQ, hdeg, Polynomial.natDegree_X_sub_C, hdegQ] at hsum
    omega

/-- Section 12.3, partition `2 + 2 + 2` obstruction:
suppose a group `G` (namely `Aut(\bar{k}/k)`) acts on three plane labels via a single homomorphism
`ψ : G →* Equiv.Perm (Fin 3)`, and for EVERY regular test `v`, the 3 distinct roots `s_v : Fin 3 → K`
of `C_v` transform by `σ (s_v i) = s_v (ψ σ i)`.
If one test `C₁` is irreducible over `k` (so `G` acts transitively on its 3 roots) and another
test `C₂` splits completely over `k` (so `G` fixes each of its 3 roots), contradiction! -/
theorem certified_rules_out_2_2_2 {k K : Type*} [Field k] [Field K] [Algebra k K]
    (ψ : (K ≃ₐ[k] K) →* Equiv.Perm (Fin 3))
    (s₁ s₂ : Fin 3 → K)
    (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs₁_act : ∀ (σ : K ≃ₐ[k] K) (i : Fin 3), σ (s₁ i) = s₁ (ψ σ i))
    (hs₂_act : ∀ (σ : K ≃ₐ[k] K) (i : Fin 3), σ (s₂ i) = s₂ (ψ σ i))
    (h₁_trans : ∀ i j : Fin 3, ∃ σ : K ≃ₐ[k] K, σ (s₁ i) = s₁ j)
    (h₂_split : ∀ (σ : K ≃ₐ[k] K) (i : Fin 3), σ (s₂ i) = s₂ i) :
    False := by
  obtain ⟨σ, hσ⟩ := h₁_trans 0 1
  have h01 : ψ σ 0 = 1 := hs₁_inj (by rw [← hs₁_act σ 0, hσ])
  have h00 : ψ σ 0 = 0 := hs₂_inj (by rw [← hs₂_act σ 0, h₂_split σ 0])
  rw [h00] at h01
  exact absurd h01 (by decide)

/-- Galois transitivity on the roots of an irreducible polynomial over `k` inside a normal
algebraic extension `K / k` (connecting `Irreducible P` to `h₁_trans` above). -/
theorem galois_transitive_on_irred_cubic_roots {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Normal k K]
    (P : Polynomial k) (hP : Irreducible P) (s : Fin 3 → K)
    (hroot : ∀ i, Polynomial.aeval (s i) P = 0) :
    ∀ i j : Fin 3, ∃ σ : K ≃ₐ[k] K, σ (s i) = s j := by
  intro i j
  have hmonic_ne : P ≠ 0 := hP.ne_zero
  have hint : ∀ r : K, Polynomial.aeval r P = 0 → IsIntegral k r := fun r hr =>
    ⟨P * Polynomial.C (P.leadingCoeff⁻¹), by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hmonic_ne), by
      rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hr, zero_mul]⟩
  have hint_i : IsIntegral k (s i) := hint (s i) (hroot i)
  have hint_j : IsIntegral k (s j) := hint (s j) (hroot j)
  have hmin_eq : minpoly k (s i) = minpoly k (s j) := by
    have hi_dvd : minpoly k (s i) ∣ P := minpoly.dvd k (s i) (hroot i)
    have hj_dvd : minpoly k (s j) ∣ P := minpoly.dvd k (s j) (hroot j)
    have hi_assoc : Associated (minpoly k (s i)) P := by
      rcases hi_dvd with ⟨q, hq⟩
      rcases hP.isUnit_or_isUnit hq with hu | hu
      · exact absurd hu (minpoly.irreducible hint_i).not_isUnit
      · exact ⟨hu.unit, by rw [hq]; simp⟩
    have hj_assoc : Associated (minpoly k (s j)) P := by
      rcases hj_dvd with ⟨q, hq⟩
      rcases hP.isUnit_or_isUnit hq with hu | hu
      · exact absurd hu (minpoly.irreducible hint_j).not_isUnit
      · exact ⟨hu.unit, by rw [hq]; simp⟩
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hint_i) (minpoly.monic hint_j)
      (hi_assoc.trans hj_assoc.symm)
  let pb_i := IntermediateField.adjoin.powerBasis hint_i
  let pb_j := IntermediateField.adjoin.powerBasis hint_j
  have hmin_pb : ∀ (r : K) (hr : IsIntegral k r),
      minpoly k (IntermediateField.adjoin.powerBasis hr).gen = minpoly k r := fun r hr => by
    rw [IntermediateField.adjoin.powerBasis_gen hr]
    exact (minpoly.algHom_eq (IntermediateField.adjoin k ({r} : Set K)).val
      (IntermediateField.adjoin k ({r} : Set K)).val.injective
      (IntermediateField.AdjoinSimple.gen k r)).symm
  let e_ij : IntermediateField.adjoin k ({s i} : Set K) ≃ₐ[k]
      IntermediateField.adjoin k ({s j} : Set K) :=
    pb_i.equivOfMinpoly pb_j (by rw [hmin_pb (s i) hint_i, hmin_pb (s j) hint_j, hmin_eq])
  let σ : K ≃ₐ[k] K := e_ij.liftNormal K
  refine ⟨σ, ?_⟩
  have hcomm := AlgEquiv.liftNormal_commutes e_ij K
    (IntermediateField.AdjoinSimple.gen k (s i))
  have hgen_i : (IntermediateField.AdjoinSimple.gen k (s i) : K) = s i := rfl
  have hgen_j : (e_ij (IntermediateField.AdjoinSimple.gen k (s i)) : K) = s j := by
    have he : e_ij pb_i.gen = pb_j.gen := PowerBasis.equivOfMinpoly_gen _ _ _
    have hi' : pb_i.gen = IntermediateField.AdjoinSimple.gen k (s i) :=
      IntermediateField.adjoin.powerBasis_gen hint_i
    have hj' : pb_j.gen = IntermediateField.AdjoinSimple.gen k (s j) :=
      IntermediateField.adjoin.powerBasis_gen hint_j
    rw [← hi', he, hj']
    rfl
  simpa [σ, hgen_i, hgen_j] using hcomm

/-- `regularCubic P` is monic of degree `3`. -/
theorem regularCubic_monic_and_deg {M : Type*} [Field M] (P : Polynomial M) :
    (regularCubic P).Monic ∧ (regularCubic P).natDegree = 3 := by
  unfold regularCubic
  set c2 : M := normalizedCoeff P 2 - 3 * bParam P
  set c3 : M := normalizedCoeff P 3 - 2 * bParam P
  have htail : (-X ^ 2 + C c2 * X - C c3 : Polynomial M).natDegree < (X ^ 3 : Polynomial M).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (-X ^ 2 + C c2 * X : Polynomial M).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X]; decide)
    have h2 : (-X ^ 2 + C c2 * X - C c3 : Polynomial M).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 ?_)
      rw [Polynomial.natDegree_C]; decide
    omega
  have heq : X ^ 3 - X ^ 2 + C c2 * X - C c3 = X ^ 3 + (-X ^ 2 + C c2 * X - C c3) := by ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree htail)
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt htail, Polynomial.natDegree_X_pow]

/-- If a monic cubic polynomial `C` over `K` becomes irreducible after mapping along an injective
ring homomorphism `f : K →+* k` (in particular `toLocalCompletion : K →+* K_u`), then `C` is
irreducible over `K`. -/
theorem cubic_irreducible_of_map_irreducible {K k : Type*} [Field K] [Field k]
    (f : K →+* k) (C : Polynomial K) (hmon : C.Monic) (hdeg : C.natDegree = 3)
    (hirr : Irreducible (C.map f)) :
    Irreducible C := by
  have hne0 : C ≠ 0 := hmon.ne_zero
  have hnotunit : ¬ IsUnit C := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have hmap : C.map f = a.map f * b.map f := by rw [hab, Polynomial.map_mul]
  have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
  have hmap_deg_a : (a.map f).natDegree = a.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective a
  have hmap_deg_b : (b.map f).natDegree = b.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective b
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have hd0 : a.natDegree = 0 := by
      rw [← hmap_deg_a]
      exact Polynomial.natDegree_eq_zero_of_isUnit hua
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]))
  · right
    have hd0 : b.natDegree = 0 := by
      rw [← hmap_deg_b]
      exact Polynomial.natDegree_eq_zero_of_isUnit hub
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0
      apply hb0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]))

end SympRank6.CubicAlgebra
