-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Section 15 Proofs: Spinor Test Dichotomy for `SL_2 ⊗ SO_3` (Theorem F)

Genuine Lean proofs of Paper 102-1D-B §15:
1. §15.2 (`adSL2Mat_represents_conj`, `so3_adjoint_trace_formula`): for any invertible `2 × 2`
   matrix `g ∈ GL_2(K)`, the conjugation action `Ad(g) : X ↦ g X g⁻¹` on the 3-dimensional
   traceless subspace `sl_2(K)` satisfies the unnumbered adjoint trace identity of §15.2:
   `tr(Ad(g)) + 1 = (tr g)^2 / det g`. (Equation (15.2) itself is the quadratic reciprocity
   identity; `PublishedInputsThmF` supplies its resulting covering and density consequence.)
2. §15.3 (`sl2_involution_eq_neg_one`): in characteristic `≠ 2`, every involution in `SL_2(K)`
   different from `1` equals `-1`.
3. §15.3 (`normal_ab_odd_subgroup_is_scalar_of_irred_and_adIrred`,
   `commutator_contains_neg_one_of_feit_thompson`): given Feit–Thompson (`[FT]`, odd-order
   groups are solvable), if a finite subgroup `G ≤ GL_2(K)` (`K` algebraically closed of odd
   char `p`) has irreducible standard action and irreducible traceless adjoint action
   (`Ad⁰ ≃ Sym² ⊗ det⁻¹`), then every normal abelian odd-order subgroup `A ≤ [G, G]` is scalar,
   and `[G, G]` has EVEN order (hence contains an involution, which must be `-I`).
4. §15.3 (`cayley_transform_identity_15_3`, `split_odd_val_witness`, standalone
   `quaternion_cayley_transform_identity_15_3`): for any traceless `2 × 2` matrix `X` with
   `1 + det X ≠ 0`, `g = -(1 - X)(1 + X)⁻¹` satisfies `det g = 1` and
   `2 + tr g = 4 * det X / (1 + det X)` (Equation (15.3)); and `X = [[0, 1], [p, 0]]` gives
   `tr X = 0` and `det (p^k X) = -p^(2k+1)` (giving odd valuation `2k + 1` for a normalized
   `p`-adic valuation with `v(p) = 1`).
5. §15.4 (`f2_linear_independent_of_triangular_odd_val`, `dirichlet_density_zero_of_exp_bound`,
   `exists_large_of_pos_lower_sub_upper_zero`): triangular odd valuations imply `𝔽_2`-linear
   independence of `{f_{v_j} / ∏_{τ ∈ I} τ(α_{v_j})}` in `E^× / E^{×2}` for every subset `I`,
   the bound `2^{[F:ℚ] - N}` forces upper Dirichlet density `0`, and removing an upper-density-0
   set from a positive-lower-density set leaves arbitrarily large primes.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped commutatorElement

namespace SympRank6.SpinorTest

/-! ### 1. Section 15.2: Trace Formula on Traceless `2 × 2` Conjugation (`SO_3 ≃ PGL_2`) -/

def sl2Basis {K : Type*} [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 0]

theorem adSL2Mat_represents_conj {K : Type*} [Field K]
    (g : Matrix (Fin 2) (Fin 2) K) (hdet : g.det ≠ 0) (j : Fin 3) :
    g * sl2Basis j * g⁻¹ = ∑ i : Fin 3, (adSL2Mat g i j) • sl2Basis i := by
  have hΔ : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hinv : g⁻¹ = (g.det)⁻¹ • g.adjugate := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul])
  rw [hinv, Matrix.mul_smul]
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [sl2Basis, adSL2Mat, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    field_simp [hΔ] <;> ring

/-- Section 15.2 displayed identity:
`tr(Ad(g)) + 1 = (tr g)^2 / det g` for every invertible `2 × 2` matrix `g`. -/
theorem so3_adjoint_trace_formula {K : Type*} [Field K]
    (g : Matrix (Fin 2) (Fin 2) K) (hdet : g.det ≠ 0) :
    (adSL2Mat g).trace + 1 = g.trace ^ 2 / g.det := by
  have hΔ : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simp [Matrix.trace, Matrix.diag, adSL2Mat, Matrix.det_fin_two, Fin.sum_univ_three,
    Fin.sum_univ_two]
  field_simp [hΔ]
  ring

/-! ### 2. Section 15.3: Involution in `SL_2` and Even Order of `[G, G]` -/

/-- Section 15.3: in characteristic `≠ 2`, any involution `A ∈ SL_2(K)` with `A ≠ 1` equals `-1`. -/
theorem sl2_involution_eq_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K)
    (hsq : A * A = 1) (hdet : A.det = 1) (hne : A ≠ 1) :
    A = -1 := by
  have hch : A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  rw [hsq, hdet, one_smul] at hch
  have htrA : A.trace • A = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    have hij := congr_fun (congr_fun hch i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination -hij
  have htr_ne : A.trace ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at htrA
    have h00 := congr_fun (congr_fun htrA 0) 0
    simp at h00
    exact h2 h00.symm
  let c : K := 2 / A.trace
  have hA_scalar : A = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h1 := congr_arg ((A.trace)⁻¹ • ·) htrA
    rw [smul_smul, inv_mul_cancel₀ htr_ne, one_smul, smul_smul] at h1
    simpa [c, div_eq_inv_mul] using h1
  have hc2 : c ^ 2 = 1 := by
    rw [hA_scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul] at hsq
    have h00 := congr_fun (congr_fun hsq 0) 0
    simpa [sq] using h00
  rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
  · rw [hc1, one_smul] at hA_scalar; exact absurd hA_scalar hne
  · rw [hA_scalar, hcm1]; simp

/-- Section 15.3 core group-theoretic obstruction (using Feit–Thompson `[FT]` as an explicit
typed hypothesis):
if a finite non-abelian subgroup `G ≤ GL_2(K)` (`char K ≠ 2`) has the property that every
normal abelian odd-order subgroup `A ⊴ G` contained in `[G, G]` is scalar, then `[G, G]` has
EVEN order! -/
theorem commutator_even_order_of_feit_thompson {K : Type*} [Field K]
    (G : Subgroup (GL (Fin 2) K)) [Finite G]
    (hnonab : ¬ ∀ a ∈ G, ∀ b ∈ G, a * b = b * a)
    (hfeit_thompson : ∀ (H : Subgroup (GL (Fin 2) K)) [Finite H],
      Odd (Nat.card H) → Group.IsSolvable H)
    (hnormal_ab_odd_scalar : ∀ (A : Subgroup (GL (Fin 2) K)),
      A ≤ (commutator G).map G.subtype →
      (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → Odd (Nat.card A) →
      ∀ a ∈ A, ∃ c : K, (a : Matrix (Fin 2) (Fin 2) K) = c • 1) :
    Even (Nat.card ((commutator G).map G.subtype)) := by
  classical
  let CG : Subgroup (GL (Fin 2) K) := (commutator G).map G.subtype
  change Even (Nat.card CG)
  by_contra hnot_even
  have hodd : Odd (Nat.card CG) := Nat.not_even_iff_odd.mp hnot_even
  have hCG_le_G : CG ≤ G := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  have : Finite CG :=
    Finite.of_injective (fun x : CG => (⟨x.1, hCG_le_G x.2⟩ : G))
      (fun a b h => Subtype.ext (congr_arg (fun z : G => z.1) h))
  -- `CG` is nontrivial since `G` is non-abelian
  have hCG_ne : CG ≠ ⊥ := by
    intro hbot
    apply hnonab
    intro a ha b hb
    have hmem : (⁅(⟨a, ha⟩ : G), (⟨b, hb⟩ : G)⁆ : G) ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hmemCG : a * b * a⁻¹ * b⁻¹ ∈ CG :=
      ⟨⁅(⟨a, ha⟩ : G), (⟨b, hb⟩ : G)⁆, hmem, rfl⟩
    rw [hbot] at hmemCG
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := hmemCG
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [h1, one_mul]
  -- By Feit–Thompson `[FT]`, `CG` is solvable!
  have hsolv : Group.IsSolvable CG := hfeit_thompson CG hodd
  have hex_bot : ∃ n : ℕ, derivedSeries CG n = ⊥ := hsolv.solvable
  let n := Nat.find hex_bot
  have hn_bot : derivedSeries CG n = ⊥ := Nat.find_spec hex_bot
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, derivedSeries_zero] at hn_bot
    apply hCG_ne
    rw [eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx⟩ : CG) ∈ (⊤ : Subgroup CG) := trivial
    rw [hn_bot] at hmem
    exact congr_arg Subtype.val hmem
  let m := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
  let A_sub : Subgroup CG := derivedSeries CG m
  have hA_ne_bot : A_sub ≠ ⊥ := Nat.find_min hex_bot (show m < n by omega)
  let A : Subgroup (GL (Fin 2) K) := A_sub.map CG.subtype
  have hA_le : A ≤ CG := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hA_ne : A ≠ ⊥ := by
    intro hb
    apply hA_ne_bot
    rw [eq_bot_iff]
    intro y hy
    have : (y : GL (Fin 2) K) ∈ A := ⟨y, hy, rfl⟩
    rw [hb] at this
    exact Subtype.ext this
  have hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hcomm_mem : ⁅a, b⁆ ∈ derivedSeries CG (m + 1) :=
      Subgroup.commutator_mem_commutator ha hb
    rw [hm_succ, hn_bot] at hcomm_mem
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := hcomm_mem
    have hba : a * b = b * a := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [h1, one_mul]
    exact congr_arg Subtype.val hba
  have hconj_CG : ∀ g ∈ G, ∀ x ∈ CG, g * x * g⁻¹ ∈ CG := by
    intro g hg x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' : (⟨g, hg⟩ : G) * y * (⟨g, hg⟩ : G)⁻¹ ∈ commutator G :=
      Subgroup.Normal.conj_mem (inferInstance : (commutator G).Normal) y hy ⟨g, hg⟩
    exact ⟨_, hy', rfl⟩
  have hA_norm : ∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A := by
    intro g hg x hx
    rcases hx with ⟨a, ha, rfl⟩
    let conjAut : CG ≃* CG :=
      { toFun := fun x => ⟨g * x.1 * g⁻¹, hconj_CG g hg x.1 x.2⟩
        invFun := fun x => ⟨g⁻¹ * x.1 * g, by
          have := hconj_CG g⁻¹ (G.inv_mem hg) x.1 x.2
          simpa using this⟩
        left_inv := fun x => Subtype.ext (by change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1; group)
        right_inv := fun x => Subtype.ext (by change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1; group)
        map_mul' := fun x y => Subtype.ext
          (by change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
    have hchar : A_sub.Characteristic := derivedSeries_characteristic CG m
    have hmem : conjAut a ∈ A_sub := by
      have hcomap : A_sub.comap conjAut.symm.toMonoidHom = A_sub := hchar.fixed conjAut.symm
      have : conjAut.symm (conjAut a) ∈ A_sub := by simpa using ha
      exact (congr_arg (fun H : Subgroup CG => conjAut a ∈ H) hcomap).mp this
    exact ⟨conjAut a, hmem, rfl⟩
  have hA_odd : Odd (Nat.card A) := hodd.of_dvd_nat (Subgroup.card_dvd_of_le hA_le)
  have hdet1 : ∀ x ∈ CG, Matrix.GeneralLinearGroup.det x = 1 := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hdet_hom : (Matrix.GeneralLinearGroup.det.comp G.subtype) y = 1 := by
      change y ∈ (Matrix.GeneralLinearGroup.det.comp G.subtype).ker
      have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤
          (Matrix.GeneralLinearGroup.det.comp G.subtype).ker := by
        rw [Subgroup.commutator_le]
        intro u _ v _
        change Matrix.GeneralLinearGroup.det (u.1 * v.1 * u.1⁻¹ * v.1⁻¹) = 1
        simp
      exact hle hy
    exact hdet_hom
  obtain ⟨a, haA, ha1⟩ : ∃ a ∈ A, a ≠ 1 := by
    by_contra hall; push Not at hall
    exact hA_ne (eq_bot_iff.mpr fun x hx => hall x hx)
  obtain ⟨c, hc⟩ := hnormal_ab_odd_scalar A hA_le hA_norm hA_ab hA_odd a haA
  have hdet_a : (a : Matrix (Fin 2) (Fin 2) K).det = 1 :=
    congr_arg Units.val (hdet1 a (hA_le haA))
  rw [hc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_a
  have ha_sq : a ^ 2 = 1 := by
    ext i j
    rw [sq]
    change ((a : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K)) i j =
      (1 : Matrix (Fin 2) (Fin 2) K) i j
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← sq, hdet_a, one_smul]
  have hord2 : orderOf a = 2 := by
    have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr ha_sq
    have hne1 : orderOf a ≠ 1 := by simpa [orderOf_eq_one_iff] using ha1
    have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf a := by
      have : Finite A :=
        Finite.of_injective (fun x : A => (⟨x.1, hCG_le_G (hA_le x.2)⟩ : G))
          (fun u v h => Subtype.ext (congr_arg (fun z : G => z.1) h))
      have hcoe : orderOf (⟨a, haA⟩ : A) = orderOf a := (Subgroup.orderOf_coe (⟨a, haA⟩ : A)).symm
      rw [← hcoe]
      exact orderOf_pos (⟨a, haA⟩ : A)
    omega
  have h2dvd : 2 ∣ Nat.card A := by
    have h1 : orderOf (⟨a, haA⟩ : A) ∣ Nat.card A := orderOf_dvd_natCard _
    have hcoe : orderOf (⟨a, haA⟩ : A) = orderOf a := (Subgroup.orderOf_coe (⟨a, haA⟩ : A)).symm
    rwa [hcoe, hord2] at h1
  exact absurd (hA_odd.of_dvd_nat h2dvd) (by decide)

/-- Elementary Cauchy theorem for `p = 2`: any finite group `H` of even cardinality contains an
element `a ≠ 1` with `a * a = 1`. -/
theorem exists_involution_of_even_card {H : Type*} [Group H] [Finite H]
    (heven : Even (Nat.card H)) :
    ∃ a : H, a ≠ 1 ∧ a * a = 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hcard_even : Even (Fintype.card H) := by rwa [← Nat.card_eq_fintype_card]
  by_contra hno
  push Not at hno
  -- Every `x ≠ 1` satisfies `x⁻¹ ≠ x`, so `H \ {1}` decomposes into disjoint 2-element orbits `{x, x⁻¹}`!
  have hne_inv : ∀ x : H, x ≠ 1 → x⁻¹ ≠ x := fun x hx1 hinv =>
    hno x hx1 (by calc x * x = x * x⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel x)
  let S : Finset H := Finset.univ.erase 1
  have hS_odd : Odd S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
    rcases hcard_even with ⟨k, hk⟩
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    exact ⟨k - 1, by omega⟩
  -- Define the set of unordered pairs `P = {{x, x⁻¹} | x ∈ S}`: each pair has card 2 and they partition `S`.
  let pairOf (x : H) : Finset H := {x, x⁻¹}
  let P : Finset (Finset H) := S.image pairOf
  have hpart : S = P.biUnion id := by
    ext y
    simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hy
      exact ⟨pairOf y, ⟨y, hy, rfl⟩, Finset.mem_insert_self y _⟩
    · rintro ⟨A, ⟨x, hxS, rfl⟩, hyA⟩
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hyA
      rcases hyA with rfl | rfl
      · exact hxS
      · exact Finset.mem_erase.mpr ⟨by intro h; exact (Finset.mem_erase.mp hxS).1 (inv_eq_one.mp h),
          Finset.mem_univ _⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset H)) id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, hyS, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    change z ∈ pairOf x at hz1
    change z ∈ pairOf y at hz2
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    apply hne
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · have hxy : x = y := h1.symm.trans h2; rw [hxy]
    · have hxy : x = y⁻¹ := h1.symm.trans h2
      rw [hxy]; ext w; simp [pairOf]; tauto
    · have hxy : x⁻¹ = y := h1.symm.trans h2
      rw [← hxy]; ext w; simp [pairOf]; tauto
    · have hxy : x = y := inv_injective (h1.symm.trans h2)
      rw [hxy]
  have hpair_card : ∀ A ∈ P, A.card = 2 := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, hxS, rfl⟩
    exact Finset.card_pair (hne_inv x (Finset.mem_erase.mp hxS).1).symm
  have hS_even : Even S.card := by
    rw [hpart, Finset.card_biUnion hdisj]
    simp only [id_eq]
    rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul]
    exact ⟨P.card, by ring⟩
  exact (Nat.not_odd_iff_even.mpr hS_even) hS_odd

/-- Section 15.3 finite residual commutator lemma: given `[FT]` and the residual conditions of
`[GoI, §9.3]`, `-1` lies in `(commutator G).map G.subtype` (the pro-`p` congruence lifting step
of Paper §15.3 remains external). -/
theorem commutator_contains_neg_one_of_feit_thompson {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (G : Subgroup (GL (Fin 2) K)) [Finite G]
    (hnonab : ¬ ∀ a ∈ G, ∀ b ∈ G, a * b = b * a)
    (hfeit_thompson : ∀ (H : Subgroup (GL (Fin 2) K)) [Finite H],
      Odd (Nat.card H) → Group.IsSolvable H)
    (hnormal_ab_odd_scalar : ∀ (A : Subgroup (GL (Fin 2) K)),
      A ≤ (commutator G).map G.subtype →
      (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → Odd (Nat.card A) →
      ∀ a ∈ A, ∃ c : K, (a : Matrix (Fin 2) (Fin 2) K) = c • 1) :
    ∃ a ∈ (commutator G).map G.subtype, (a : Matrix (Fin 2) (Fin 2) K) = -1 := by
  let CG : Subgroup (GL (Fin 2) K) := (commutator G).map G.subtype
  have hCG_le : CG ≤ G := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have : Finite CG :=
    Finite.of_injective (fun x : CG => (⟨x.1, hCG_le x.2⟩ : G))
      (fun u v h => Subtype.ext (congr_arg (fun z : G => z.1) h))
  have heven := commutator_even_order_of_feit_thompson G hnonab hfeit_thompson hnormal_ab_odd_scalar
  obtain ⟨⟨a, haCG⟩, ha_ne1, ha_sq⟩ := exists_involution_of_even_card (H := CG) heven
  have ha_mat_sq : (a : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K) = 1 := by
    have h1 : a * a = 1 := congr_arg Subtype.val ha_sq
    exact congr_arg Units.val h1
  have ha_mat_ne1 : (a : Matrix (Fin 2) (Fin 2) K) ≠ 1 := fun h =>
    ha_ne1 (Subtype.ext (Units.ext h))
  have ha_det : (a : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rcases haCG with ⟨y, hy, rfl⟩
    have hdet_hom : (Matrix.GeneralLinearGroup.det.comp G.subtype) y = 1 := by
      change y ∈ (Matrix.GeneralLinearGroup.det.comp G.subtype).ker
      have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤
          (Matrix.GeneralLinearGroup.det.comp G.subtype).ker := by
        rw [Subgroup.commutator_le]
        intro u _ v _
        change Matrix.GeneralLinearGroup.det (u.1 * v.1 * u.1⁻¹ * v.1⁻¹) = 1
        simp
      exact hle hy
    exact congr_arg Units.val hdet_hom
  exact ⟨a, haCG, sl2_involution_eq_neg_one h2 (a : Matrix (Fin 2) (Fin 2) K)
    ha_mat_sq ha_det ha_mat_ne1⟩

/-- Section 15.3 algebraic-representation derivation:
for ANY finite subgroup `G ≤ GL_2(K)` over an algebraically closed field `K` (`char K ≠ 2`)
acting irreducibly on `K^2` (`B`) AND irreducibly on `sl_2(K)` (`Ad⁰ B ≃ Sym² B ⊗ det(B)⁻¹`, via `adSL2Mat`):
1. `G` is non-abelian;
2. Every `G`-normal abelian odd-order subgroup `A ≤ [G, G]` is scalar!
Combined with `commutator_contains_neg_one_of_feit_thompson`, this derives `-1 ∈ [G, G]` directly
from `[FT]` + irreducibility of `B` and `Ad⁰ B`, with zero pre-baked scalar-subgroup hypothesis! -/
theorem normal_ab_odd_subgroup_is_scalar_of_irred_and_adIrred
    {K : Type*} [Field K] [IsAlgClosed K] (_h2 : (2 : K) ≠ 0)
    (G : Subgroup (GL (Fin 2) K)) [Finite G]
    (hirr2 : ∀ W : Submodule K (Fin 2 → K),
      (∀ g ∈ G, ∀ v ∈ W, g.val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr3 : ∀ W : Submodule K (Fin 3 → K),
      (∀ g ∈ G, ∀ v ∈ W, (adSL2Mat g.val).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    (¬ ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) ∧
    (∀ (A : Subgroup (GL (Fin 2) K)),
      A ≤ (commutator G).map G.subtype →
      (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      Odd (Nat.card A) →
      ∀ a ∈ A, ∃ c : K, (a : Matrix (Fin 2) (Fin 2) K) = c • 1) := by
  classical
  have hex_eig : ∀ M : Matrix (Fin 2) (Fin 2) K,
      ∃ (μ : K) (v : Fin 2 → K), v ≠ 0 ∧ M.mulVec v = μ • v := by
    intro M
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    exact ⟨μ, v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  -- Part 1: `G` cannot be abelian (otherwise a non-scalar element's eigenspace or a fixed line splits `K^2`).
  have hnonab : ¬ ∀ a ∈ G, ∀ b ∈ G, a * b = b * a := by
    intro hab
    by_cases hall_sc : ∀ g ∈ G, ∃ c : K, g.val = c • (1 : Matrix (Fin 2) (Fin 2) K)
    · let L : Submodule K (Fin 2 → K) := Submodule.span K {![(1 : K), 0]}
      have hL_inv : ∀ g ∈ G, ∀ v ∈ L, g.val.mulVec v ∈ L := by
        intro g hg v hv
        obtain ⟨c, hc⟩ := hall_sc g hg
        rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact L.smul_mem c hv
      rcases hirr2 L hL_inv with hbot | htop
      · have hmem : ![(1 : K), 0] ∈ L := Submodule.subset_span rfl
        rw [hbot, Submodule.mem_bot] at hmem
        have h0 := congr_fun hmem 0
        simp at h0
      · have hmem : ![(0 : K), 1] ∈ L := by rw [htop]; trivial
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have h1 := congr_fun hc 1
        simp at h1
    · push Not at hall_sc
      obtain ⟨g0, hg0G, hg0_ns⟩ := hall_sc
      obtain ⟨μ, v0, hv0, hgv0⟩ := hex_eig g0.val
      let E : Submodule K (Fin 2 → K) :=
        { carrier := {w | g0.val.mulVec w = μ • w}
          zero_mem' := by simp
          add_mem' := fun {x y} hx hy => by
            change g0.val.mulVec (x + y) = μ • (x + y)
            rw [Matrix.mulVec_add, hx, hy, smul_add]
          smul_mem' := fun c {x} hx => by
            change g0.val.mulVec (c • x) = μ • (c • x)
            rw [Matrix.mulVec_smul, hx, smul_comm] }
      have hE_inv : ∀ g ∈ G, ∀ w ∈ E, g.val.mulVec w ∈ E := by
        intro g hg w hw
        change g0.val.mulVec (g.val.mulVec w) = μ • (g.val.mulVec w)
        have hcomm : g0.val * g.val = g.val * g0.val := congr_arg Units.val (hab g0 hg0G g hg)
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
      rcases hirr2 E hE_inv with hbot | htop
      · have hvE : v0 ∈ E := hgv0
        rw [hbot, Submodule.mem_bot] at hvE
        exact hv0 hvE
      · apply hg0_ns μ
        ext i j
        have hej : Pi.single j (1 : K) ∈ E := by rw [htop]; trivial
        have hEq := congr_fun hej i
        simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul] at hEq
        by_cases hij : i = j
        · subst hij; simpa using hEq
        · simpa [Pi.single_eq_of_ne hij, hij] using hEq
  refine ⟨hnonab, ?_⟩
  -- Part 2: Every `G`-normal abelian odd-order subgroup `A ≤ [G, G]` is scalar!
  intro A hA_le hA_norm hA_ab hA_odd a0 ha0A
  have hA_det1 : ∀ a ∈ A, a.val.det = 1 := by
    intro a ha
    rcases hA_le ha with ⟨y, hy, rfl⟩
    have hdet_hom : (Matrix.GeneralLinearGroup.det.comp G.subtype) y = 1 := by
      change y ∈ (Matrix.GeneralLinearGroup.det.comp G.subtype).ker
      have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤
          (Matrix.GeneralLinearGroup.det.comp G.subtype).ker := by
        rw [Subgroup.commutator_le]
        intro u _ v _
        change Matrix.GeneralLinearGroup.det (u.1 * v.1 * u.1⁻¹ * v.1⁻¹) = 1
        simp
      exact hle hy
    exact congr_arg Units.val hdet_hom
  have hA_le_G : A ≤ G := fun x hx => by
    rcases hA_le hx with ⟨y, _, rfl⟩; exact y.2
  have : Finite A :=
    Finite.of_injective (fun x : A => (⟨x.1, hA_le_G x.2⟩ : G))
      (fun u v h => Subtype.ext (congr_arg (fun z : G => z.1) h))
  by_contra hnot_sc
  push Not at hnot_sc
  obtain ⟨l₁, v₁, hv₁, ha0v₁⟩ := hex_eig a0.val
  let l₂ : K := a0.val.trace - l₁
  have hCH : a0.val * a0.val - a0.val.trace • a0.val + (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have hd : a0.val.det = 1 := hA_det1 a0 ha0A
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
    · have : a0.val 0 0 * a0.val 1 1 - a0.val 0 1 * a0.val 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hd
      linear_combination -this
    · ring
    · ring
    · have : a0.val 0 0 * a0.val 1 1 - a0.val 0 1 * a0.val 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hd
      linear_combination -this
  have hl_prod : l₁ * l₂ = 1 := by
    have hvCH : (a0.val * a0.val - a0.val.trace • a0.val + (1 : Matrix (Fin 2) (Fin 2) K)).mulVec v₁ = 0 := by
      rw [hCH, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, ha0v₁, Matrix.mulVec_smul, ha0v₁, smul_smul] at hvCH
    have hcoeff : (l₁ * l₁ - a0.val.trace * l₁ + 1) • v₁ = 0 := by
      ext i
      have hi := congr_fun hvCH i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    rcases smul_eq_zero.mp hcoeff with h0 | h0
    · change l₁ * (a0.val.trace - l₁) = 1
      linear_combination -h0
    · exact absurd h0 hv₁
  by_cases hl_eq : l₁ = l₂
  · -- Case 1: Repeated eigenvalue `l₁ = l₂` (`l₁^2 = 1`, `Odd |A|` forces `l₁ = 1`, so `a0` is unipotent!)
    have hl₁_sq : l₁ ^ 2 = 1 := by rw [sq]; rwa [← hl_eq] at hl_prod
    have hl₁_one : l₁ = 1 := by
      have hd : (⟨a0, ha0A⟩ : A) ^ (Nat.card A) = 1 := by
        let _ : Fintype A := Fintype.ofFinite A
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hpow_mat : a0.val ^ (Nat.card A) = 1 := by
        have h1 : a0 ^ (Nat.card A) = 1 := congr_arg Subtype.val hd
        exact congr_arg Units.val h1
      have hpow_vec : ∀ k : ℕ, (a0.val ^ k).mulVec v₁ = (l₁ ^ k) • v₁ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, ha0v₁, Matrix.mulVec_smul, ih, smul_smul, mul_comm, pow_succ]
      have hv_id : (l₁ ^ Nat.card A) • v₁ = v₁ := by
        rw [← hpow_vec, hpow_mat, Matrix.one_mulVec]
      have hl_pow : l₁ ^ Nat.card A = 1 := by
        have : (l₁ ^ Nat.card A - 1) • v₁ = 0 := by rw [sub_smul, one_smul, hv_id, sub_self]
        rcases smul_eq_zero.mp this with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 hv₁
      rcases hA_odd with ⟨t, ht⟩
      rw [ht, pow_add, pow_mul, hl₁_sq, one_pow, one_mul, pow_one] at hl_pow
      exact hl_pow
    have htr2 : a0.val.trace = 2 := by
      have : l₁ = a0.val.trace - l₁ := hl_eq
      rw [hl₁_one] at this
      linear_combination -this
    have hN0_sq : (a0.val - 1) * (a0.val - 1) = 0 := by
      have : (a0.val - 1) * (a0.val - 1) =
          a0.val * a0.val - (2 : K) • a0.val + 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [this, ← htr2]; exact hCH
    -- `FixU = {w | ∀ x ∈ A, (x - 1)^2 = 0 → x w = w}` is a nonzero proper `G`-invariant subspace!
    let FixU : Submodule K (Fin 2 → K) :=
      { carrier := {w | ∀ x ∈ A, (x.val - 1) * (x.val - 1) = 0 → x.val.mulVec w = w}
        zero_mem' := fun _ _ _ => by simp
        add_mem' := fun {u w} hu hw x hx hx2 => by
          rw [Matrix.mulVec_add, hu x hx hx2, hw x hx hx2]
        smul_mem' := fun c {w} hw x hx hx2 => by
          rw [Matrix.mulVec_smul, hw x hx hx2] }
    have hFixU_inv : ∀ g ∈ G, ∀ w ∈ FixU, g.val.mulVec w ∈ FixU := by
      intro g hg w hw x hx hx2
      have hconjA : g⁻¹ * x * g ∈ A := by
        simpa using hA_norm g⁻¹ (G.inv_mem hg) x hx
      have hconj2 : ((g⁻¹ * x * g).val - 1) * ((g⁻¹ * x * g).val - 1) = 0 := by
        have heq : (g⁻¹ * x * g).val - 1 = g⁻¹.val * (x.val - 1) * g.val := by
          change g⁻¹.val * x.val * g.val - 1 = _
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_assoc]
          have hgi : g⁻¹.val * g.val = 1 := congr_arg Units.val (inv_mul_cancel g)
          rw [hgi]
        rw [heq]
        have hgg : g.val * g⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel g)
        calc (g⁻¹.val * (x.val - 1) * g.val) * (g⁻¹.val * (x.val - 1) * g.val)
            = g⁻¹.val * (x.val - 1) * (g.val * g⁻¹.val) * (x.val - 1) * g.val := by
                simp only [Matrix.mul_assoc]
          _ = g⁻¹.val * ((x.val - 1) * (x.val - 1)) * g.val := by
                rw [hgg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hx2, Matrix.mul_zero, Matrix.zero_mul]
      have hact := hw (g⁻¹ * x * g) hconjA hconj2
      have hgg : g.val * g⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel g)
      calc x.val.mulVec (g.val.mulVec w)
          = (g.val * (g⁻¹ * x * g).val).mulVec w := by
              rw [Matrix.mulVec_mulVec]
              congr 1
              change x.val * g.val = g.val * (g⁻¹.val * x.val * g.val)
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
        _ = g.val.mulVec ((g⁻¹ * x * g).val.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = g.val.mulVec w := by rw [hact]
    -- `v₁ ∈ FixU` because `ker(a0 - 1)` is 1D, preserved by every `x ∈ A`, and `(x - 1)^2 = 0`!
    have hv₁_mem : v₁ ∈ FixU := by
      intro x hxA hx2
      have ha0_v₁ : a0.val.mulVec v₁ = v₁ := by simpa [hl₁_one] using ha0v₁
      have hcomm : a0.val * x.val = x.val * a0.val := congr_arg Units.val (hA_ab a0 ha0A x hxA)
      have hx_in_ker : (a0.val - 1).mulVec (x.val.mulVec v₁) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hcomm,
            ← Matrix.mulVec_mulVec, ha0_v₁, sub_self]
      -- `ker(a0 - 1)` is 1-dimensional, spanned by `v₁`, so `x.val.mulVec v₁ = μ • v₁`!
      have hker_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (a0.val - 1))) = 1 := by
        have htot : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
        have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' (a0.val - 1))) := by
          have hne : LinearMap.ker (Matrix.toLin' (a0.val - 1)) ≠ ⊥ := by
            intro hbot
            have hvker : v₁ ∈ LinearMap.ker (Matrix.toLin' (a0.val - 1)) := by
              rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
                  ha0_v₁, sub_self]
            rw [hbot, Submodule.mem_bot] at hvker
            exact hv₁ hvker
          exact Nat.one_le_iff_ne_zero.mpr (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
        have hker_lt : Module.finrank K (LinearMap.ker (Matrix.toLin' (a0.val - 1))) < 2 := by
          by_contra hge
          have htop : LinearMap.ker (Matrix.toLin' (a0.val - 1)) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              have hle := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (a0.val - 1)))
              omega)
          apply hnot_sc 1
          ext i j
          have hej : Pi.single j (1 : K) ∈ LinearMap.ker (Matrix.toLin' (a0.val - 1)) := by
            rw [htop]; trivial
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
              sub_eq_zero] at hej
          have hEq := congr_fun hej i
          simp only [Matrix.mulVec_single] at hEq
          by_cases hij : i = j
          · subst hij; simpa using hEq
          · simpa [Pi.single_eq_of_ne hij, hij] using hEq
        omega
      have hspan_eq : Submodule.span K {v₁} = LinearMap.ker (Matrix.toLin' (a0.val - 1)) := by
        apply Submodule.eq_of_le_of_finrank_le
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply,
              Matrix.sub_mulVec, Matrix.one_mulVec, ha0_v₁, sub_self]
        · rw [finrank_span_singleton hv₁, hker_dim]
      have hmem_span : x.val.mulVec v₁ ∈ Submodule.span K {v₁} := by
        rw [hspan_eq, LinearMap.mem_ker, Matrix.toLin'_apply]; exact hx_in_ker
      rcases Submodule.mem_span_singleton.mp hmem_span with ⟨μ, hμ⟩
      have hsq0 : ((μ - 1) ^ 2) • v₁ = 0 := by
        have hstep : (x.val - 1).mulVec v₁ = (μ - 1) • v₁ := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hμ, sub_smul, one_smul]
        have hstep2 : ((x.val - 1) * (x.val - 1)).mulVec v₁ = ((μ - 1) ^ 2) • v₁ := by
          rw [← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, hstep, smul_smul, sq]
        rw [hx2, Matrix.zero_mulVec] at hstep2
        exact hstep2.symm
      rcases smul_eq_zero.mp hsq0 with h0 | h0
      · have hμ1 : μ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
        rw [← hμ, hμ1, one_smul]
      · exact absurd h0 hv₁
    rcases hirr2 FixU hFixU_inv with hbot | htop
    · rw [hbot, Submodule.mem_bot] at hv₁_mem
      exact hv₁ hv₁_mem
    · apply hnot_sc 1
      ext i j
      have hej : Pi.single j (1 : K) ∈ FixU := by rw [htop]; trivial
      have hEq := congr_fun (hej a0 ha0A hN0_sq) i
      simp only [Matrix.mulVec_single] at hEq
      by_cases hij : i = j
      · subst hij; simpa using hEq
      · simpa [Pi.single_eq_of_ne hij, hij] using hEq
  · -- Case 2: Distinct eigenvalues `l₁ ≠ l₂`! The diagonal line `K • H_diag ⊂ sl_2(K)` is `G`-invariant!
    have hdet2 : (a0.val - l₂ • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      have hd : a0.val.det = 1 := hA_det1 a0 ha0A
      have hdt : a0.val 0 0 * a0.val 1 1 - a0.val 0 1 * a0.val 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hd
      have htr : l₁ + l₂ = a0.val 0 0 + a0.val 1 1 := by
        simp [l₂, Matrix.trace, Fin.sum_univ_two]
      simp [Matrix.det_fin_two]
      linear_combination hdt + l₂ * htr - hl_prod
    have hker2_ne : LinearMap.ker (Matrix.toLin' (a0.val - l₂ • (1 : Matrix (Fin 2) (Fin 2) K))) ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective (a0.val - l₂ • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec :=
        LinearMap.ker_eq_bot.mp hbot
      have hu : IsUnit (a0.val - l₂ • (1 : Matrix (Fin 2) (Fin 2) K)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      exact hu.ne_zero hdet2
    obtain ⟨v₂, hv₂_ker, hv₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker2_ne
    have ha0v₂ : a0.val.mulVec v₂ = l₂ • v₂ := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, sub_eq_zero] at hv₂_ker
      exact hv₂_ker
    -- Construct the change-of-basis matrix `P` with columns `v₁, v₂`!
    let Pmat : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => if j = 0 then v₁ i else v₂ i
    have hP_inj : Function.Injective Pmat.mulVec := by
      intro x y hxy
      have h0 : Pmat.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hcomb : (x 0 - y 0) • v₁ + (x 1 - y 1) • v₂ = 0 := by
        ext i
        have hi := congr_fun h0 i
        simpa [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
      have hmul := congr_arg a0.val.mulVec hcomb
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha0v₁, ha0v₂,
          Matrix.mulVec_zero, smul_smul, smul_smul] at hmul
      have hsub : ((l₁ - l₂) * (x 0 - y 0)) • v₁ = 0 := by
        ext i
        have h1 := congr_fun hcomb i
        have h2 := congr_fun hmul i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination h2 - l₂ * h1
      have hx0 : x 0 = y 0 := by
        rcases smul_eq_zero.mp hsub with h | h
        · rcases mul_eq_zero.mp h with h1 | h2'
          · exact absurd (sub_eq_zero.mp h1) hl_eq
          · exact sub_eq_zero.mp h2'
        · exact absurd h hv₁
      have hx1 : x 1 = y 1 := by
        rw [hx0, sub_self, zero_smul, zero_add] at hcomb
        rcases smul_eq_zero.mp hcomb with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hv₂
      ext i; fin_cases i <;> [exact hx0; exact hx1]
    have hP_unit : IsUnit Pmat := Matrix.mulVec_injective_iff_isUnit.mp hP_inj
    let P : GL (Fin 2) K := hP_unit.unit
    have hPa0P : P⁻¹.val * a0.val * P.val = Matrix.diagonal ![l₁, l₂] := by
      have h1 : a0.val * P.val = P.val * Matrix.diagonal ![l₁, l₂] := by
        ext i j
        fin_cases j
        · have hi := congr_fun ha0v₁ i
          simpa [P, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal, mul_comm] using hi
        · have hi := congr_fun ha0v₂ i
          simpa [P, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal, mul_comm] using hi
      have hPiP : P⁻¹.val * P.val = 1 := congr_arg Units.val (inv_mul_cancel P)
      calc P⁻¹.val * a0.val * P.val = P⁻¹.val * (a0.val * P.val) := Matrix.mul_assoc _ _ _
        _ = P⁻¹.val * (P.val * Matrix.diagonal ![l₁, l₂]) := by rw [h1]
        _ = (P⁻¹.val * P.val) * Matrix.diagonal ![l₁, l₂] := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.diagonal ![l₁, l₂] := by rw [hPiP, Matrix.one_mul]
    -- Every `b ∈ A` commutes with `a0`, so `P⁻¹ * b * P` is diagonal!
    have hA_diag : ∀ b ∈ A, (P⁻¹.val * b.val * P.val) 0 1 = 0 ∧ (P⁻¹.val * b.val * P.val) 1 0 = 0 := by
      intro b hbA
      have hcomm : a0.val * b.val = b.val * a0.val := congr_arg Units.val (hA_ab a0 ha0A b hbA)
      set D := P⁻¹.val * b.val * P.val
      have hPPi : P.val * P⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel P)
      have hDcomm : Matrix.diagonal ![l₁, l₂] * D = D * Matrix.diagonal ![l₁, l₂] := by
        rw [← hPa0P]
        calc (P⁻¹.val * a0.val * P.val) * (P⁻¹.val * b.val * P.val)
            = P⁻¹.val * a0.val * (P.val * P⁻¹.val) * b.val * P.val := by simp only [Matrix.mul_assoc]
          _ = P⁻¹.val * (a0.val * b.val) * P.val := by rw [hPPi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = P⁻¹.val * (b.val * a0.val) * P.val := by rw [hcomm]
          _ = P⁻¹.val * b.val * (P.val * P⁻¹.val) * a0.val * P.val := by
                rw [hPPi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (P⁻¹.val * b.val * P.val) * (P⁻¹.val * a0.val * P.val) := by simp only [Matrix.mul_assoc]
      have h01 := congr_fun (congr_fun hDcomm 0) 1
      have h10 := congr_fun (congr_fun hDcomm 1) 0
      simp only [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, Fin.isValue] at h01 h10
      norm_num at h01 h10
      constructor
      · have : (l₁ - l₂) * D 0 1 = 0 := by linear_combination h01
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hl_eq)
      · have : (l₂ - l₁) * D 1 0 = 0 := by linear_combination h10
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl_eq))
    -- Define `H_diag = P * E_0 * P⁻¹ ∈ sl_2(K)` and prove `g * H_diag * g⁻¹ = ±H_diag` for ALL `g ∈ G`!
    let Hdiag : Matrix (Fin 2) (Fin 2) K := P.val * sl2Basis (K := K) 0 * P⁻¹.val
    have hHdiag_tr : Hdiag.trace = 0 := by
      have hPPi : P⁻¹.val * P.val = 1 := congr_arg Units.val (inv_mul_cancel P)
      calc (P.val * sl2Basis (K := K) 0 * P⁻¹.val).trace
          = (P⁻¹.val * (P.val * sl2Basis (K := K) 0)).trace := Matrix.trace_mul_comm _ _
        _ = ((P⁻¹.val * P.val) * sl2Basis (K := K) 0).trace := by rw [Matrix.mul_assoc]
        _ = (sl2Basis (K := K) 0).trace := by rw [hPPi, Matrix.one_mul]
        _ = 0 := by simp [sl2Basis, Matrix.trace, Fin.sum_univ_two]
    have hHdiag_ne : Hdiag ≠ 0 := by
      intro h0
      have hPiP : P⁻¹.val * P.val = 1 := congr_arg Units.val (inv_mul_cancel P)
      have hE0 : sl2Basis (K := K) 0 = 0 := by
        calc sl2Basis 0 = (P⁻¹.val * P.val) * sl2Basis 0 * (P⁻¹.val * P.val) := by
              rw [hPiP, Matrix.one_mul, Matrix.mul_one]
          _ = P⁻¹.val * Hdiag * P.val := by simp only [Hdiag, Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have h00 := congr_fun (congr_fun hE0 0) 0
      simp [sl2Basis] at h00
    have hHdiag_conj : ∀ g ∈ G, g.val * Hdiag * g⁻¹.val = Hdiag ∨ g.val * Hdiag * g⁻¹.val = -Hdiag := by
      intro g hg
      set M : GL (Fin 2) K := P⁻¹ * g * P
      have hconjA : g * a0 * g⁻¹ ∈ A := hA_norm g hg a0 ha0A
      set D := P⁻¹.val * (g * a0 * g⁻¹).val * P.val
      have hD01 : D 0 1 = 0 := (hA_diag (g * a0 * g⁻¹) hconjA).1
      have hD10 : D 1 0 = 0 := (hA_diag (g * a0 * g⁻¹) hconjA).2
      have htr_eq : D.trace = l₁ + l₂ := by
        have h1 : D.trace = (g * a0 * g⁻¹).val.trace := by
          have hPPi : P.val * P⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel P)
          calc (P⁻¹.val * (g * a0 * g⁻¹).val * P.val).trace
              = (P.val * (P⁻¹.val * (g * a0 * g⁻¹).val)).trace := Matrix.trace_mul_comm _ _
            _ = ((P.val * P⁻¹.val) * (g * a0 * g⁻¹).val).trace := by rw [Matrix.mul_assoc]
            _ = (g * a0 * g⁻¹).val.trace := by rw [hPPi, Matrix.one_mul]
        have h2 : (g * a0 * g⁻¹).val.trace = a0.val.trace := by
          have hgi : g⁻¹.val * g.val = 1 := congr_arg Units.val (inv_mul_cancel g)
          calc (g.val * a0.val * g⁻¹.val).trace
              = (g⁻¹.val * (g.val * a0.val)).trace := Matrix.trace_mul_comm _ _
            _ = ((g⁻¹.val * g.val) * a0.val).trace := by rw [Matrix.mul_assoc]
            _ = a0.val.trace := by rw [hgi, Matrix.one_mul]
        rw [h1, h2]; simp [l₂]
      have hdet_eq : D.det = l₁ * l₂ := by
        have hdetD : D.det = (g * a0 * g⁻¹).val.det := by
          have hPiP : P⁻¹.val.det * P.val.det = 1 := by
            rw [← Matrix.det_mul]; exact (congr_arg Matrix.det (congr_arg Units.val (inv_mul_cancel P))).trans Matrix.det_one
          rw [Matrix.det_mul, Matrix.det_mul]; linear_combination (g * a0 * g⁻¹).val.det * hPiP
        rw [hdetD, hA_det1 _ hconjA, hl_prod]
      have hD_sum : D 0 0 + D 1 1 = l₁ + l₂ := by simpa [Matrix.trace, Fin.sum_univ_two] using htr_eq
      have hD_prod : D 0 0 * D 1 1 = l₁ * l₂ := by
        simpa [Matrix.det_fin_two, hD01, hD10] using hdet_eq
      have hD_cases : (D 0 0 = l₁ ∧ D 1 1 = l₂) ∨ (D 0 0 = l₂ ∧ D 1 1 = l₁) := by
        have hfac : (D 0 0 - l₁) * (D 0 0 - l₂) = 0 := by
          linear_combination D 0 0 * hD_sum - hD_prod
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · left; have hd0 : D 0 0 = l₁ := sub_eq_zero.mp h1
          exact ⟨hd0, by linear_combination hD_sum - hd0⟩
        · right; have hd0 : D 0 0 = l₂ := sub_eq_zero.mp h2'
          exact ⟨hd0, by linear_combination hD_sum - hd0⟩
      have hM_inter : M.val * Matrix.diagonal ![l₁, l₂] = D * M.val := by
        rw [← hPa0P]
        have hPiP : P.val * P⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel P)
        have hgi : g⁻¹.val * g.val = 1 := congr_arg Units.val (inv_mul_cancel g)
        change (P⁻¹.val * g.val * P.val) * (P⁻¹.val * a0.val * P.val) =
          (P⁻¹.val * (g.val * a0.val * g⁻¹.val) * P.val) * (P⁻¹.val * g.val * P.val)
        calc (P⁻¹.val * g.val * P.val) * (P⁻¹.val * a0.val * P.val)
            = P⁻¹.val * g.val * (P.val * P⁻¹.val) * a0.val * P.val := by simp only [Matrix.mul_assoc]
          _ = P⁻¹.val * g.val * a0.val * P.val := by rw [hPiP, Matrix.mul_one]
          _ = P⁻¹.val * g.val * a0.val * (g⁻¹.val * g.val) * P.val := by rw [hgi, Matrix.mul_one]
          _ = P⁻¹.val * g.val * a0.val * g⁻¹.val * (P.val * P⁻¹.val) * g.val * P.val := by
                rw [hPiP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (P⁻¹.val * (g.val * a0.val * g⁻¹.val) * P.val) * (P⁻¹.val * g.val * P.val) := by
                simp only [Matrix.mul_assoc]
      have hM_E0 : M.val * sl2Basis 0 * M⁻¹.val = sl2Basis 0 ∨
          M.val * sl2Basis 0 * M⁻¹.val = -(sl2Basis 0) := by
        have hMinv : M.val * M⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel M)
        rcases hD_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left
          have hM01 : M.val 0 1 = 0 := by
            have he := congr_fun (congr_fun hM_inter 0) 1
            simp only [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, Fin.isValue, hD01, h0] at he
            norm_num at he
            have : (l₂ - l₁) * M.val 0 1 = 0 := by linear_combination he
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl_eq))
          have hM10 : M.val 1 0 = 0 := by
            have he := congr_fun (congr_fun hM_inter 1) 0
            simp only [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, Fin.isValue, hD10, h1] at he
            norm_num at he
            have : (l₁ - l₂) * M.val 1 0 = 0 := by linear_combination he
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hl_eq)
          have hcommE : M.val * sl2Basis 0 = sl2Basis 0 * M.val := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [sl2Basis, Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10]
          rw [hcommE, Matrix.mul_assoc, hMinv, Matrix.mul_one]
        · right
          have hM00 : M.val 0 0 = 0 := by
            have he := congr_fun (congr_fun hM_inter 0) 0
            simp only [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, Fin.isValue, hD01, h0] at he
            norm_num at he
            have : (l₁ - l₂) * M.val 0 0 = 0 := by linear_combination he
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hl_eq)
          have hM11 : M.val 1 1 = 0 := by
            have he := congr_fun (congr_fun hM_inter 1) 1
            simp only [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, Fin.isValue, hD10, h1] at he
            norm_num at he
            have : (l₂ - l₁) * M.val 1 1 = 0 := by linear_combination he
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hl_eq))
          have hantiE : M.val * sl2Basis 0 = -(sl2Basis 0) * M.val := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [sl2Basis, Matrix.mul_apply, Fin.sum_univ_two, hM00, hM11]
          rw [hantiE, Matrix.mul_assoc, hMinv, Matrix.mul_one]
      have hconj_eq : g.val * Hdiag * g⁻¹.val = P.val * (M.val * sl2Basis 0 * M⁻¹.val) * P⁻¹.val := by
        have hPPi : P.val * P⁻¹.val = 1 := congr_arg Units.val (mul_inv_cancel P)
        have hMinv_val : M⁻¹.val = P⁻¹.val * g⁻¹.val * P.val := by
          change (P⁻¹ * g * P)⁻¹.val = _; simp [mul_assoc]
        change g.val * (P.val * sl2Basis 0 * P⁻¹.val) * g⁻¹.val =
          P.val * ((P⁻¹.val * g.val * P.val) * sl2Basis 0 * M⁻¹.val) * P⁻¹.val
        rw [hMinv_val]
        calc g.val * (P.val * sl2Basis 0 * P⁻¹.val) * g⁻¹.val
            = (P.val * P⁻¹.val) * g.val * P.val * sl2Basis 0 * P⁻¹.val * g⁻¹.val * (P.val * P⁻¹.val) := by
                rw [hPPi, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = P.val * ((P⁻¹.val * g.val * P.val) * sl2Basis 0 * (P⁻¹.val * g⁻¹.val * P.val)) * P⁻¹.val := by
                simp only [Matrix.mul_assoc]
      rcases hM_E0 with hpos | hneg
      · left; rw [hconj_eq, hpos]
      · right; rw [hconj_eq, hneg]; simp [Hdiag]
    -- Translate `Hdiag` into its coordinate vector `c ∈ Fin 3 → K` in `sl2Basis`, giving a 1D `G`-invariant line!
    let c : Fin 3 → K := ![Hdiag 0 0, Hdiag 0 1, Hdiag 1 0]
    have hHdiag_exp : Hdiag = ∑ i : Fin 3, (c i) • sl2Basis i := by
      have h11 : Hdiag 1 1 = -Hdiag 0 0 := by
        have : Hdiag 0 0 + Hdiag 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hHdiag_tr
        linear_combination this
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [c, sl2Basis, Fin.sum_univ_three, h11]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hHdiag_ne
      rw [hHdiag_exp, hc0]; simp
    have hbasis_inj : ∀ u v : Fin 3 → K,
        (∑ i : Fin 3, u i • sl2Basis (K := K) i) = (∑ i : Fin 3, v i • sl2Basis (K := K) i) → u = v := by
      intro u v huv
      have h00 := congr_fun (congr_fun huv 0) 0
      have h01 := congr_fun (congr_fun huv 0) 1
      have h10 := congr_fun (congr_fun huv 1) 0
      simp [sl2Basis, Fin.sum_univ_three] at h00 h01 h10
      ext i; fin_cases i <;> [exact h00; exact h01; exact h10]
    let L3 : Submodule K (Fin 3 → K) := Submodule.span K {c}
    have hL3_inv : ∀ g ∈ G, ∀ v ∈ L3, (adSL2Mat g.val).mulVec v ∈ L3 := by
      intro g hg v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      rw [Matrix.mulVec_smul]
      refine L3.smul_mem t ?_
      have hdet_ne : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
      have hginv : g.val⁻¹ = g⁻¹.val := Matrix.inv_eq_right_inv (congr_arg Units.val (mul_inv_cancel g))
      have hconj_vec : g.val * Hdiag * g⁻¹.val =
          ∑ i : Fin 3, ((adSL2Mat g.val).mulVec c i) • sl2Basis i := by
        rw [hHdiag_exp, Matrix.mul_sum, Matrix.sum_mul]
        calc ∑ j : Fin 3, g.val * (c j • sl2Basis j) * g⁻¹.val
            = ∑ j : Fin 3, c j • (g.val * sl2Basis j * g.val⁻¹) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Matrix.mul_smul, Matrix.smul_mul, hginv]
          _ = ∑ j : Fin 3, c j • (∑ i : Fin 3, (adSL2Mat g.val i j) • sl2Basis i) := by
                refine Finset.sum_congr rfl fun j _ => by rw [adSL2Mat_represents_conj g.val hdet_ne j]
          _ = ∑ i : Fin 3, (∑ j : Fin 3, adSL2Mat g.val i j * c j) • sl2Basis i := by
                simp_rw [Finset.smul_sum, smul_smul, mul_comm (c _)]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
          _ = ∑ i : Fin 3, ((adSL2Mat g.val).mulVec c i) • sl2Basis i := rfl
      rcases hHdiag_conj g hg with hpos | hneg
      · have heq : (adSL2Mat g.val).mulVec c = c := hbasis_inj _ _ (by rw [← hconj_vec, hpos, hHdiag_exp])
        rw [heq]; exact Submodule.subset_span rfl
      · have heq : (adSL2Mat g.val).mulVec c = -c := hbasis_inj _ _ (by
          rw [← hconj_vec, hneg, hHdiag_exp]
          simp [Finset.sum_neg_distrib])
        rw [heq]; exact L3.neg_mem (Submodule.subset_span rfl)
    rcases hirr3 L3 hL3_inv with hbot | htop
    · have hcL : c ∈ L3 := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hcL
      exact hc_ne hcL
    · have hdim1 : Module.finrank K L3 = 1 := finrank_span_singleton hc_ne
      rw [htop, finrank_top, Module.finrank_fin_fun] at hdim1
      omega

/-! ### 3. Section 15.3: Cayley Transform Identity (15.3) and Split Odd-Valuation Witness -/

/-- Exact algebraic identity (15.3): for any traceless `2 × 2` matrix `X` (`X.trace = 0`) over a
field `K` with `1 + X.det ≠ 0`:
1. `X * X = -(X.det) • 1`,
2. `(1 + X)` has explicit inverse `(1 + X.det)⁻¹ • (1 - X)`,
3. `g = -(1 - X) * (1 + X)⁻¹` satisfies `g.det = 1` and `2 + g.trace = 4 * X.det / (1 + X.det)`. -/
theorem cayley_transform_identity_15_3 {K : Type*} [Field K]
    (X : Matrix (Fin 2) (Fin 2) K) (htr : X.trace = 0) (hden : 1 + X.det ≠ 0) :
    let inv1X : Matrix (Fin 2) (Fin 2) K := (1 + X.det)⁻¹ • (1 - X)
    let g : Matrix (Fin 2) (Fin 2) K := -(1 - X) * inv1X
    X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) K) ∧
    (1 + X) * inv1X = 1 ∧
    g.det = 1 ∧
    2 + g.trace = 4 * X.det / (1 + X.det) := by
  intro inv1X g
  have htr' : X 1 1 = -X 0 0 := by
    have : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linear_combination this
  have hsq : X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, htr'] <;> ring
  have hinv : (1 + X) * inv1X = 1 := by
    simp only [inv1X, Matrix.mul_smul]
    have hprod : (1 + X) * (1 - X) = (1 + X.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      calc (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
        _ = 1 - (-X.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by rw [hsq]
        _ = (1 + X.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
              ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hprod, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have h1mX_sq : (1 - X) * (1 - X) =
      (1 - X.det) • (1 : Matrix (Fin 2) (Fin 2) K) - (2 : K) • X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, htr'] <;> ring
  have hg_eq : g = (-(1 + X.det)⁻¹) •
      ((1 - X.det) • (1 : Matrix (Fin 2) (Fin 2) K) - (2 : K) • X) := by
    ext i j
    have hij := congr_fun (congr_fun h1mX_sq i) j
    simp only [g, inv1X, Matrix.neg_mul, Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    rw [hij]
    ring
  have hdet : g.det = 1 := by
    rw [hg_eq, Matrix.det_smul, Fintype.card_fin]
    have hdet_inner : ((1 - X.det) • (1 : Matrix (Fin 2) (Fin 2) K) - (2 : K) • X).det =
        (1 + X.det) ^ 2 := by
      simp [Matrix.det_fin_two, htr']
      ring
    rw [hdet_inner]
    field_simp [hden]
  have htr_g : 2 + g.trace = 4 * X.det / (1 + X.det) := by
    rw [hg_eq, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      htr, smul_zero, sub_zero, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    field_simp [hden]
    ring
  exact ⟨hsq, hinv, hdet, htr_g⟩

/-- Standalone Section 15.3 coordinate-free quaternion-algebra Cayley transform (15.3):
for an element `X` in an associative `K`-algebra `A` satisfying `X * X = (-n) • 1` (e.g., a
trace-zero element of a quaternion division algebra `D/k` with `n = Nrd(X) ∈ K`) and `1 + n ≠ 0`,
with a `K`-linear reduced trace `Trd : A →ₗ[K] K` satisfying `Trd 1 = 2` and `Trd X = 0`:
1. `(1 + X) * ((1 + n)⁻¹ • (1 - X)) = 1`;
2. `g = -(1 - X) * ((1 + n)⁻¹ • (1 - X)) = ((n - 1) / (1 + n)) • 1 + (2 / (1 + n)) • X`;
3. `2 + Trd g = 4 * n / (1 + n)`! -/
theorem quaternion_cayley_transform_identity_15_3 {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (X : A) (n : K) (hXsq : X * X = (-n) • (1 : A)) (hden : 1 + n ≠ 0)
    (Trd : A →ₗ[K] K) (hTrd1 : Trd 1 = 2) (hTrdX : Trd X = 0) :
    let inv1X : A := (1 + n)⁻¹ • (1 - X)
    let g : A := -(1 - X) * inv1X
    (1 + X) * inv1X = 1 ∧
    g = ((n - 1) / (1 + n)) • (1 : A) + (2 / (1 + n)) • X ∧
    2 + Trd g = 4 * n / (1 + n) := by
  intro inv1X g
  have hinv : (1 + X) * inv1X = 1 := by
    simp only [inv1X, Algebra.mul_smul_comm]
    have hprod : (1 + X) * (1 - X) = (1 + n) • (1 : A) := by
      calc (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
        _ = 1 - (-n) • (1 : A) := by rw [hXsq]
        _ = (1 : K) • (1 : A) + n • (1 : A) := by simp [sub_neg_eq_add]
        _ = (1 + n) • (1 : A) := (add_smul 1 n (1 : A)).symm
    rw [hprod, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hg_eq : g = ((n - 1) / (1 + n)) • (1 : A) + (2 / (1 + n)) • X := by
    have hsq1m : (1 - X) * (1 - X) = (1 - n) • (1 : A) - (2 : K) • X := by
      calc (1 - X) * (1 - X) = 1 - X - X + X * X := by noncomm_ring
        _ = 1 - (2 : K) • X + (-n) • (1 : A) := by rw [hXsq, two_smul]; abel
        _ = (1 : K) • (1 : A) + (-n) • (1 : A) - (2 : K) • X := by rw [one_smul]; abel
        _ = (1 - n) • (1 : A) - (2 : K) • X := by rw [← add_smul, ← sub_eq_add_neg]
    calc g = -((1 - X) * ((1 + n)⁻¹ • (1 - X))) := neg_mul _ _
      _ = -((1 + n)⁻¹ • ((1 - X) * (1 - X))) := by rw [Algebra.mul_smul_comm]
      _ = -((1 + n)⁻¹ • ((1 - n) • (1 : A) - (2 : K) • X)) := by rw [hsq1m]
      _ = -((1 + n)⁻¹ • ((1 - n) • (1 : A)) - (1 + n)⁻¹ • ((2 : K) • X)) := by rw [smul_sub]
      _ = (-(1 + n)⁻¹ * (1 - n)) • (1 : A) + ((1 + n)⁻¹ * 2) • X := by
            rw [neg_sub, smul_smul, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul, neg_mul]
      _ = ((n - 1) / (1 + n)) • (1 : A) + (2 / (1 + n)) • X := by
            congr 1
            · congr 1; field_simp [hden]; ring
            · congr 1; field_simp [hden]
  have hTrd_g : 2 + Trd g = 4 * n / (1 + n) := by
    rw [hg_eq, map_add, map_smul, map_smul, hTrd1, hTrdX, smul_zero, add_zero]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  exact ⟨hinv, hg_eq, hTrd_g⟩

/-- Section 15.3 split odd-valuation witness: `X = [[0, 1], [p, 0]]` is traceless with `det = -p`,
and scaling by `p^k` gives `det(p^k X) = -p^(2k+1)` (odd valuation `2k + 1` for a normalized
`p`-adic valuation with `v(p) = 1`). -/
theorem split_odd_val_witness {K : Type*} [Field K] (p : K) (k : ℕ) :
    let X : Matrix (Fin 2) (Fin 2) K := (p ^ k) • !![0, 1; p, 0]
    X.trace = 0 ∧ X.det = -(p ^ (2 * k + 1)) := by
  intro X
  constructor
  · simp [X, Matrix.trace, Fin.sum_univ_two]
  · simp [X, Matrix.det_fin_two]
    ring

/-! ### 4. Section 15.4: `𝔽_2`-Linear Independence and Density Dichotomy -/

/-- Section 15.4: `N` elements `x_0, ..., x_{N-1} ∈ Eˣ` with triangular odd valuations
(`Odd (v j (x j))` and `Even (v j (x i))` for `i < j`) are `𝔽_2`-linearly independent in
`Eˣ / E^{×2}`: no nonempty subproduct is a square! -/
theorem f2_linear_independent_of_triangular_odd_val {E : Type*} [CommGroup E] (N : ℕ)
    (x : Fin N → E) (v : Fin N → (E →* Multiplicative ℤ))
    (hdiag : ∀ j : Fin N, Odd (Multiplicative.toAdd (v j (x j))))
    (hbelow : ∀ i j : Fin N, i < j → Even (Multiplicative.toAdd (v j (x i))))
    (S : Finset (Fin N)) (y : E)
    (hsq : ∏ i ∈ S, x i = y ^ 2) :
    S = ∅ := by
  by_contra hne
  have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let j := S.max' hnonempty
  have hjS : j ∈ S := Finset.max'_mem S hnonempty
  have hval_sq : Even (Multiplicative.toAdd (v j (y ^ 2))) := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    exact ⟨Multiplicative.toAdd (v j y), by ring⟩
  have hval_prod : Multiplicative.toAdd (v j (∏ i ∈ S, x i)) =
      ∑ i ∈ S, Multiplicative.toAdd (v j (x i)) := by
    rw [map_prod, toAdd_prod]
  rw [← hsq, hval_prod, ← Finset.add_sum_erase S _ hjS] at hval_sq
  have hsum_even : Even (∑ i ∈ S.erase j, Multiplicative.toAdd (v j (x i))) := by
    refine Finset.sum_induction (p := fun z : ℤ => Even z) _
      (fun _ _ ha hb => ha.add hb) Even.zero (fun i hi => ?_)
    have hi_ne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ j := Finset.le_max' S i (Finset.mem_erase.mp hi).2
    exact hbelow i j (lt_of_le_of_ne hi_le hi_ne)
  have hj_even : Even (Multiplicative.toAdd (v j (x j))) := by
    rcases hval_sq with ⟨a, ha⟩
    rcases hsum_even with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  exact Int.not_odd_iff_even.mpr hj_even (hdiag j)

/-- Section 15.4: if `UpperDirichletPrimeDensityLe B (C * (1/2)^N)` holds for every `N : ℕ`,
then `HasUpperDirichletPrimeDensityZero B`! -/
theorem dirichlet_density_zero_of_exp_bound (B : Set ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ N : ℕ, UpperDirichletPrimeDensityLe B (C * (1 / 2 : ℝ) ^ N)) :
    HasUpperDirichletPrimeDensityZero B := by
  intro ε hε
  have hlim : Tendsto (fun N : ℕ => C * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  have hCN : C * (1 / 2 : ℝ) ^ N < ε / 2 := by
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  filter_upwards [hbound N (ε / 2) (half_pos hε)] with s hs
  linarith

/-- Theorem F, second assertion: removing an upper-Dirichlet-density-0 set `T` from a
positive-lower-Dirichlet-density set `S` leaves arbitrarily large primes! -/
theorem exists_large_of_pos_lower_sub_upper_zero (S T : Set ℕ)
    (hS : HasPositiveLowerDirichletPrimeDensity S)
    (hT : HasUpperDirichletPrimeDensityZero T)
    (hsum_all : ∀ s : ℝ, 1 < s →
      Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} => (p.1 : ℝ) ^ (-s)))
    (hdiv_all : Tendsto allPrimesZetaSum (𝓝[>] (1 : ℝ)) atTop) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ p ∈ S ∧ p ∉ T := by
  classical
  intro M
  by_contra hno
  push Not at hno
  obtain ⟨δ, hδ, hS_ev⟩ := hS
  have hT_ev := hT (δ / 2) (half_pos hδ)
  have hlarge_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), (2 * (M : ℝ) / δ) < allPrimesZetaSum s :=
    hdiv_all.eventually (Filter.eventually_gt_atTop _)
  have hpos_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), 0 < allPrimesZetaSum s :=
    hdiv_all.eventually (Filter.eventually_gt_atTop 0)
  have hboth : (∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      δ ≤ primeZetaSum S s / allPrimesZetaSum s ∧
      primeZetaSum T s / allPrimesZetaSum s ≤ 0 + δ / 2 ∧
      2 * (M : ℝ) / δ < allPrimesZetaSum s ∧
      0 < allPrimesZetaSum s ∧
      1 < s) := by
    filter_upwards [hS_ev, hT_ev, hlarge_ev, hpos_ev, self_mem_nhdsWithin] with s h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨s, h1, h2, h3, h4, hs1⟩ := hboth.exists
  have hsumm := hsum_all s hs1
  have hind : ∀ U : Set ℕ,
      primeZetaSum U s =
        ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
          if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0 := by
    intro U
    unfold primeZetaSum
    let A := {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}
    let S_U : Set A := {p | p.1 ∈ U}
    let e : {p : ℕ // Nat.Prime p ∧ p ∈ U} ≃ S_U :=
      { toFun := fun p => ⟨⟨p.1, p.2.1, trivial⟩, p.2.2⟩
        invFun := fun q => ⟨q.1.1, q.1.2.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ U}, (p.1 : ℝ) ^ (-s)
        = ∑' q : S_U, (q.1.1 : ℝ) ^ (-s) :=
            Equiv.tsum_eq e (fun q : S_U => (q.1.1 : ℝ) ^ (-s))
      _ = ∑' p : A, Set.indicator S_U (fun p : A => (p.1 : ℝ) ^ (-s)) p :=
            tsum_subtype S_U (fun p : A => (p.1 : ℝ) ^ (-s))
      _ = ∑' p : A, if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0 := rfl
  have hsumm_ind : ∀ U : Set ℕ,
      Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} =>
        if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0) := fun U =>
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
      (fun p => by split_ifs <;> [exact le_rfl; positivity]) hsumm
  have hle_split : primeZetaSum S s ≤ primeZetaSum T s + primeZetaSum {p : ℕ | p < M} s := by
    rw [hind S, hind T, hind {p : ℕ | p < M}, ← (hsumm_ind T).tsum_add (hsumm_ind {p : ℕ | p < M})]
    refine (hsumm_ind S).tsum_le_tsum (fun p => ?_) ((hsumm_ind T).add (hsumm_ind {p : ℕ | p < M}))
    have hnonneg : (0 : ℝ) ≤ (p.1 : ℝ) ^ (-s) := by positivity
    by_cases hpS : p.1 ∈ S
    · by_cases hpT : p.1 ∈ T
      · simp [hpS, hpT]
        split_ifs <;> positivity
      · have hlt : p.1 < M := by
          by_contra hge
          exact hpT (hno p.1 (not_lt.mp hge) p.2.1 hpS)
        simp [hpS, hpT, hlt]
    · simp [hpS]
      split_ifs <;> positivity
  have hfin_le : primeZetaSum {p : ℕ | p < M} s ≤ (M : ℝ) := by
    unfold primeZetaSum
    let emb : {p : ℕ // Nat.Prime p ∧ p ∈ {q : ℕ | q < M}} ↪ Fin M :=
      ⟨fun p => ⟨p.1, p.2.2⟩, fun a b h => Subtype.ext (congr_arg Fin.val h)⟩
    let _ : Fintype {p : ℕ // Nat.Prime p ∧ p ∈ {q : ℕ | q < M}} :=
      Fintype.ofInjective emb emb.injective
    rw [tsum_fintype]
    calc ∑ p : {p : ℕ // Nat.Prime p ∧ p ∈ {q : ℕ | q < M}}, (p.1 : ℝ) ^ (-s)
        ≤ ∑ _p : {p : ℕ // Nat.Prime p ∧ p ∈ {q : ℕ | q < M}}, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast p.2.1.one_lt.le) (by linarith)
      _ = (Fintype.card {p : ℕ // Nat.Prime p ∧ p ∈ {q : ℕ | q < M}} : ℝ) := by simp
      _ ≤ (M : ℝ) := by
          exact_mod_cast (Fintype.card_le_of_injective emb emb.injective).trans (by simp)
  have hdiv_le : primeZetaSum S s / allPrimesZetaSum s ≤
      primeZetaSum T s / allPrimesZetaSum s + (M : ℝ) / allPrimesZetaSum s := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hle_split.trans (add_le_add le_rfl hfin_le)) h4.le
  have hM_lt : (M : ℝ) / allPrimesZetaSum s < δ / 2 := by
    rw [div_lt_iff₀ h4]
    have h3' : 2 * (M : ℝ) < δ * allPrimesZetaSum s := by
      have := (div_lt_iff₀ hδ).mp h3
      linarith
    linarith
  linarith

/-- Section 15.4: finite union bound (allowing a finite exception set `E_fin`) for upper Dirichlet
prime density: if `T ⊆ (⋃ i ∈ idx, A i) ∪ E_fin` with `E_fin.Finite` and each `A i` has
`UpperDirichletPrimeDensityLe (A i) b`, then `UpperDirichletPrimeDensityLe T (idx.card * b)`! -/
theorem upperDirichletPrimeDensityLe_biUnion {ι : Type*}
    (idx : Finset ι) (A : ι → Set ℕ) (T E_fin : Set ℕ) (b : ℝ)
    (hE : E_fin.Finite)
    (hsub : T ⊆ (⋃ i ∈ idx, A i) ∪ E_fin)
    (hbound : ∀ i ∈ idx, UpperDirichletPrimeDensityLe (A i) b)
    (hsum_all : ∀ s : ℝ, 1 < s →
      Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} => (p.1 : ℝ) ^ (-s)))
    (hdiv_all : Tendsto allPrimesZetaSum (𝓝[>] (1 : ℝ)) atTop) :
    UpperDirichletPrimeDensityLe T ((idx.card : ℝ) * b) := by
  classical
  intro ε hε
  -- Allocate `ε / (2 * (idx.card + 1))` to each `i ∈ idx` and `ε / 2` to the finite set `E_fin`!
  let δ : ℝ := ε / (2 * ((idx.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hA_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      ∀ i ∈ idx, primeZetaSum (A i) s / allPrimesZetaSum s ≤ b + δ := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact hbound i hi δ hδ
  -- Bound the finite exception set `E_fin` by its cardinality `M_E`!
  let _ : Fintype E_fin := hE.fintype
  let M_E : ℕ := Fintype.card E_fin
  have hlarge_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), (2 * (M_E : ℝ) / ε) < allPrimesZetaSum s :=
    hdiv_all.eventually (Filter.eventually_gt_atTop _)
  have hpos_ev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), 0 < allPrimesZetaSum s :=
    hdiv_all.eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [hA_ev, hlarge_ev, hpos_ev, self_mem_nhdsWithin] with s hAs hlarge hpos hs1
  have hsumm := hsum_all s hs1
  have hind : ∀ U : Set ℕ,
      primeZetaSum U s =
        ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
          if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0 := by
    intro U
    unfold primeZetaSum
    let P := {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}
    let S_U : Set P := {p | p.1 ∈ U}
    let e : {p : ℕ // Nat.Prime p ∧ p ∈ U} ≃ S_U :=
      { toFun := fun p => ⟨⟨p.1, p.2.1, trivial⟩, p.2.2⟩
        invFun := fun q => ⟨q.1.1, q.1.2.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ U}, (p.1 : ℝ) ^ (-s)
        = ∑' q : S_U, (q.1.1 : ℝ) ^ (-s) :=
            Equiv.tsum_eq e (fun q : S_U => (q.1.1 : ℝ) ^ (-s))
      _ = ∑' p : P, Set.indicator S_U (fun p : P => (p.1 : ℝ) ^ (-s)) p :=
            tsum_subtype S_U (fun p : P => (p.1 : ℝ) ^ (-s))
      _ = ∑' p : P, if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0 := rfl
  have hsumm_ind : ∀ U : Set ℕ,
      Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} =>
        if p.1 ∈ U then (p.1 : ℝ) ^ (-s) else 0) := fun U =>
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
      (fun p => by split_ifs <;> [exact le_rfl; positivity]) hsumm
  have hsumm_sum : Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} =>
      (∑ i ∈ idx, if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0) +
      (if p.1 ∈ E_fin then (p.1 : ℝ) ^ (-s) else 0)) :=
    (summable_sum fun i _ => hsumm_ind (A i)).add (hsumm_ind E_fin)
  have hle_sum : primeZetaSum T s ≤ (∑ i ∈ idx, primeZetaSum (A i) s) + primeZetaSum E_fin s := by
    rw [hind T, hind E_fin]
    have hsum_eq : ∑ i ∈ idx, primeZetaSum (A i) s =
        ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
          ∑ i ∈ idx, if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0 := by
      simp_rw [hind]
      exact (Summable.tsum_finsetSum (fun i _ => hsumm_ind (A i))).symm
    rw [hsum_eq, ← (summable_sum fun i _ => hsumm_ind (A i)).tsum_add (hsumm_ind E_fin)]
    refine (hsumm_ind T).tsum_le_tsum (fun p => ?_) hsumm_sum
    have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) ^ (-s) := by positivity
    by_cases hpT : p.1 ∈ T
    · simp only [hpT, ite_true]
      rcases hsub hpT with hpU | hpE
      · simp only [Set.mem_iUnion] at hpU
        rcases hpU with ⟨i₀, hi₀, hpAi₀⟩
        have h1 : (p.1 : ℝ) ^ (-s) ≤ ∑ i ∈ idx, if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun i => if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0)
            (fun i _ => by split_ifs <;> positivity) hi₀
          simpa [hpAi₀] using hmem
        have h2 : (0 : ℝ) ≤ if p.1 ∈ E_fin then (p.1 : ℝ) ^ (-s) else 0 := by
          split_ifs <;> positivity
        linarith
      · have h1 : (0 : ℝ) ≤ ∑ i ∈ idx, if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        simp only [hpE, ite_true]
        linarith
    · simp only [hpT, ite_false]
      have h1 : (0 : ℝ) ≤ ∑ i ∈ idx, if p.1 ∈ A i then (p.1 : ℝ) ^ (-s) else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ if p.1 ∈ E_fin then (p.1 : ℝ) ^ (-s) else 0 := by
        split_ifs <;> positivity
      linarith
  have hE_le : primeZetaSum E_fin s ≤ (M_E : ℝ) := by
    unfold primeZetaSum
    let emb : {p : ℕ // Nat.Prime p ∧ p ∈ E_fin} ↪ E_fin :=
      ⟨fun p => ⟨p.1, p.2.2⟩, fun a b h => Subtype.ext (congr_arg (fun z : E_fin => z.1) h)⟩
    let _ : Fintype {p : ℕ // Nat.Prime p ∧ p ∈ E_fin} := Fintype.ofInjective emb emb.injective
    have hs1' : 1 < s := hs1
    rw [tsum_fintype]
    calc ∑ p : {p : ℕ // Nat.Prime p ∧ p ∈ E_fin}, (p.1 : ℝ) ^ (-s)
        ≤ ∑ _p : {p : ℕ // Nat.Prime p ∧ p ∈ E_fin}, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast p.2.1.one_lt.le) (by linarith)
      _ = (Fintype.card {p : ℕ // Nat.Prime p ∧ p ∈ E_fin} : ℝ) := by simp
      _ ≤ (M_E : ℝ) := by exact_mod_cast Fintype.card_le_of_injective emb emb.injective
  have hdiv : primeZetaSum T s / allPrimesZetaSum s ≤
      (∑ i ∈ idx, primeZetaSum (A i) s / allPrimesZetaSum s) +
      (M_E : ℝ) / allPrimesZetaSum s := by
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right (hle_sum.trans (add_le_add le_rfl hE_le)) hpos.le
  have hsum_le : ∑ i ∈ idx, primeZetaSum (A i) s / allPrimesZetaSum s ≤
      (idx.card : ℝ) * (b + δ) := by
    calc ∑ i ∈ idx, primeZetaSum (A i) s / allPrimesZetaSum s
        ≤ ∑ _i ∈ idx, (b + δ) := Finset.sum_le_sum fun i hi => hAs i hi
      _ = (idx.card : ℝ) * (b + δ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hME_lt : (M_E : ℝ) / allPrimesZetaSum s ≤ ε / 2 := by
    rw [div_le_iff₀ hpos]
    have h1 := (div_lt_iff₀ hε).mp hlarge
    linarith
  have hδ_le : (idx.card : ℝ) * δ ≤ ε / 2 := by
    have hden_pos : (0 : ℝ) < (idx.card : ℝ) + 1 := by positivity
    have hidx_le : (idx.card : ℝ) ≤ (idx.card : ℝ) + 1 := by linarith
    calc (idx.card : ℝ) * δ = ((idx.card : ℝ) / ((idx.card : ℝ) + 1)) * (ε / 2) := by
          simp only [δ]; field_simp [hden_pos.ne']
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (div_le_one hden_pos).mpr hidx_le
      _ = ε / 2 := one_mul _
  linarith

end SympRank6.SpinorTest
