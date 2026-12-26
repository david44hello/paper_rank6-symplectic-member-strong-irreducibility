-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Section 14 Proofs: Cubic Splitting-Field Independence, `(S_3)^{hN}` Cycle-Product Uniformity,
and Natural / Dirichlet Density-One Conclusions (Theorem E)

Genuine Lean proofs of Paper 102-1D-B §14:
1. §14.1 (`s3_normal_without_three_cycle_is_bot`, `s3_no_index_three_normal`,
   `s3_joint_group_exists_three_cycle_and_one`):
   abstract subgroup theorems on `S_3` showing a normal subgroup of `C_3` or `S_3` with no
   3-cycle is trivial, `S_3` has no quotient of order 3, and if `H ≤ S_3` contains a 3-cycle,
   then a subdirect subgroup of `H × H'` that is not an isomorphism graph contains `(c, 1)`
   with `orderOf c = 3`.
2. §14.2 (`s3_eq_top_of_three_cycle_and_transposition`, `prod_eq_top_of_surj_fst_and_snd_le`,
   `s3_pow_inductive_top`): abstract finite-group inductive generation of `(S_3)^N` and `(S_3)^{hN}`
   from step-by-step 3-cycles and transpositions (used conditional on the tower data supplied in
   `PublishedInputsThmE`).
3. §14.2 (`s3_tuple_failure_fraction_le`, `tendsto_union_bound_zero`, `exists_N_union_bound_lt`):
   in `(S_3)^N`, the fraction missing a 3-cycle is `(2/3)^N`, the fraction missing `1` is
   `(5/6)^N`, and for any `h ≥ 1`, `h ((2/3)^N + (5/6)^N) → 0` as `N → ∞`, giving (14.1).
4. §14.3 (`cycle_product_fiber_card`, `cycle_multi_column_failure_fraction_le`,
   `galois_full_group_cycle_failure_fraction_le`):
   for ANY cycle length `f ≥ 1` and ANY fixed lifts `a_0, ..., a_{f-1} ∈ S_3`, the returning
   product `∏_{i < f} (a_i * x_i)` over uniform `x ∈ (S_3)^f` is UNIFORM on `S_3` (each fiber
   has exact cardinality `6^(f - 1)`), so across `N` independent columns the failure fraction
   is at most `(2/3)^N + (5/6)^N` for EVERY `N ≥ 1` (combinatorial deduction conditional on
   the finite-group tower data in `PublishedInputsThmE`).
5. §14.3 (`hasNaturalPrimeDensity_one_of_compl_upper_le`, `hasNaturalPrimeDensity_one_of_subset`,
   `hasDirichletPrimeDensity_one_inter`):
   upper natural density `0` for the complement of a set `S` gives natural density `1` for `S`
   (certification implies strong irreducibility via the block-stability and projective-comparison
   bridges, giving an inclusion of complements), monotonicity of natural density `1`, and
   intersecting two Dirichlet density-1 sets gives Dirichlet density `1`.
-/

noncomputable section

open Finset Filter Topology

namespace SympRank6.DensityCounting

/-! ### Computable Order-2 / Order-3 Predicates on `S_3` -/

/-- Computable predicate for a transposition (order 2) in `S_3`. -/
def isOrd2 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := σ ≠ 1 ∧ σ * σ = 1

/-- Computable predicate for a 3-cycle (order 3) in `S_3`. -/
def isOrd3 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := σ ≠ 1 ∧ σ * σ * σ = 1

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (isOrd2 σ) :=
  inferInstanceAs (Decidable (σ ≠ 1 ∧ σ * σ = 1))

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (isOrd3 σ) :=
  inferInstanceAs (Decidable (σ ≠ 1 ∧ σ * σ * σ = 1))

theorem orderOf_eq_two_iff_isOrd2 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderOf σ = 2 ↔ isOrd2 σ := by
  constructor
  · intro h
    refine ⟨by intro h1; rw [h1, orderOf_one] at h; omega, ?_⟩
    have hpow := pow_orderOf_eq_one σ
    rw [h, sq] at hpow
    exact hpow
  · rintro ⟨hne, hsq⟩
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [sq]; exact hsq)
    have hne1 : orderOf σ ≠ 1 := by simpa [orderOf_eq_one_iff] using hne
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

theorem orderOf_eq_three_iff_isOrd3 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderOf σ = 3 ↔ isOrd3 σ := by
  constructor
  · intro h
    refine ⟨by intro h1; rw [h1, orderOf_one] at h; omega, ?_⟩
    have hpow := pow_orderOf_eq_one σ
    rw [h] at hpow
    simpa [pow_succ, pow_zero] using hpow
  · rintro ⟨hne, hcub⟩
    have hdvd : orderOf σ ∣ 3 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by simpa [pow_succ, pow_zero] using hcub)
    have hne1 : orderOf σ ≠ 1 := by simpa [orderOf_eq_one_iff] using hne
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hnot2 : orderOf σ ≠ 2 := by intro h2; rw [h2] at hdvd; exact absurd hdvd (by decide)
    omega

/-! ### 1. Section 14.1: Cubic Splitting-Field Galois Group Lemma -/

/-- Explicit list of all 3 transpositions and 2 three-cycles in `S_3` (avoids deep `decide`
reduction on iterated `Equiv.Perm` multiplication). -/
theorem s3_isOrd2_cases (y : Equiv.Perm (Fin 3)) (hy : isOrd2 y) :
    y = Equiv.swap 0 1 ∨ y = Equiv.swap 0 2 ∨ y = Equiv.swap 1 2 := by
  revert y hy; decide

theorem s3_isOrd3_cases (u : Equiv.Perm (Fin 3)) (hu : isOrd3 u) :
    u = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ u = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert u hu; decide

theorem s3_conj_transp_prod_isOrd3 (y u : Equiv.Perm (Fin 3))
    (hy : isOrd2 y) (hu : isOrd3 u) :
    isOrd3 (y * (u * y * u⁻¹)) := by
  have huinv : u⁻¹ = u * u := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hu.2)
  rw [huinv]
  rcases s3_isOrd2_cases y hy with rfl | rfl | rfl <;>
    rcases s3_isOrd3_cases u hu with rfl | rfl <;> decide

/-- A normal subgroup of `C_3` or `S_3` containing no 3-cycle is trivial (§14.1). -/
theorem s3_normal_without_three_cycle_is_bot
    (H N : Subgroup (Equiv.Perm (Fin 3)))
    (h3 : ∃ g ∈ H, orderOf g = 3)
    (_hNH : N ≤ H)
    (hnorm : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hno3 : ∀ n ∈ N, orderOf n ≠ 3) :
    N = ⊥ := by
  by_contra hne
  obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_bot_iff.mpr fun y hy => hall y hy)
  have hx_not3 : ¬ isOrd3 x := fun h => hno3 x hxN ((orderOf_eq_three_iff_isOrd3 x).mpr h)
  have hx2 : isOrd2 x := by
    have hcases : ∀ y : Equiv.Perm (Fin 3), y ≠ 1 → ¬ isOrd3 y → isOrd2 y := by decide
    exact hcases x hx1 hx_not3
  obtain ⟨g, hgH, hg3⟩ := h3
  have hg3' : isOrd3 g := (orderOf_eq_three_iff_isOrd3 g).mp hg3
  have hmem : x * (g * x * g⁻¹) ∈ N := N.mul_mem hxN (hnorm g hgH x hxN)
  have hord_mem : isOrd3 (x * (g * x * g⁻¹)) := s3_conj_transp_prod_isOrd3 x g hx2 hg3'
  exact hno3 _ hmem ((orderOf_eq_three_iff_isOrd3 _).mpr hord_mem)

/-- Section 14.1: `S_3` has no normal subgroup of index 3 (no cyclic quotient of order 3). -/
theorem s3_no_index_three_normal (N : Subgroup (Equiv.Perm (Fin 3))) [N.Normal] :
    N.index ≠ 3 := by
  intro hidx
  have hmul := Subgroup.card_mul_index N
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h6, hidx] at hmul
  have hcard2 : Nat.card N = 2 := by omega
  have hne : N ≠ ⊥ := by
    intro hb; rw [hb, Subgroup.card_bot] at hcard2; omega
  obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_bot_iff.mpr fun y hy => hall y hy)
  have hx2 : isOrd2 x := by
    have hdvd : orderOf x ∣ 2 := by
      rw [← hcard2]
      have h1 : orderOf (⟨x, hxN⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
      have h2 : orderOf (⟨x, hxN⟩ : N) = orderOf x := (Subgroup.orderOf_coe (⟨x, hxN⟩ : N)).symm
      rwa [h2] at h1
    have hne1 : orderOf x ≠ 1 := by simpa [orderOf_eq_one_iff] using hx1
    have hpos : 0 < orderOf x := orderOf_pos x
    have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact (orderOf_eq_two_iff_isOrd2 x).mp (by omega)
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hg3' : isOrd3 g := by decide
  have hord3 : isOrd3 (x * (g * x * g⁻¹)) := s3_conj_transp_prod_isOrd3 x g hx2 hg3'
  have hmem : x * (g * x * g⁻¹) ∈ N := N.mul_mem hxN (Subgroup.Normal.conj_mem ‹N.Normal› x hxN g)
  have h3eq : orderOf (x * (g * x * g⁻¹)) = 3 := (orderOf_eq_three_iff_isOrd3 _).mpr hord3
  have h3dvd : 3 ∣ 2 := by
    rw [← hcard2]
    have h1 : orderOf (⟨x * (g * x * g⁻¹), hmem⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
    have h2 : orderOf (⟨x * (g * x * g⁻¹), hmem⟩ : N) = orderOf (x * (g * x * g⁻¹)) :=
      (Subgroup.orderOf_coe (⟨x * (g * x * g⁻¹), hmem⟩ : N)).symm
    rwa [h2, h3eq] at h1
  exact absurd h3dvd (by decide)

/-- Section 14.1 standalone abstract subgroup theorem:
if `H, H' ≤ S_3` with `H` containing a 3-cycle and `G_joint ≤ H × H'` has surjective
projections onto `H` and `H'` and is NOT the graph of an isomorphism `H' ≃* H`, then `G_joint`
contains an element `(c, 1)` with `orderOf c = 3`. -/
theorem s3_joint_group_exists_three_cycle_and_one
    (H H' : Subgroup (Equiv.Perm (Fin 3)))
    (h3 : ∃ g ∈ H, orderOf g = 3)
    (G_joint : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
    (hsub : ∀ x ∈ G_joint, x.1 ∈ H ∧ x.2 ∈ H')
    (hsurj1 : ∀ a ∈ H, ∃ b, (a, b) ∈ G_joint)
    (hsurj2 : ∀ b ∈ H', ∃ a, (a, b) ∈ G_joint)
    (hnograph : ¬ ∃ φ : H' ≃* H,
      ∀ x (hx : x ∈ G_joint), (⟨x.1, (hsub x hx).1⟩ : H) = φ ⟨x.2, (hsub x hx).2⟩) :
    ∃ g ∈ G_joint, orderOf g.1 = 3 ∧ g.2 = 1 := by
  classical
  let N : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {a | (a, (1 : Equiv.Perm (Fin 3))) ∈ G_joint}
      one_mem' := G_joint.one_mem
      mul_mem' := fun ha hb => by simpa using G_joint.mul_mem ha hb
      inv_mem' := fun ha => by simpa using G_joint.inv_mem ha }
  have hNH : N ≤ H := fun a ha => (hsub (a, 1) ha).1
  have hNnorm : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g hg n hn
    obtain ⟨b, hgb⟩ := hsurj1 g hg
    have hconj := G_joint.mul_mem (G_joint.mul_mem hgb hn) (G_joint.inv_mem hgb)
    simpa [N] using hconj
  by_contra hno
  push Not at hno
  have hno3 : ∀ n ∈ N, orderOf n ≠ 3 := fun n hn h3 => hno (n, 1) hn h3 rfl
  have hNbot : N = ⊥ := s3_normal_without_three_cycle_is_bot H N h3 hNH hNnorm hno3
  -- Since `N = ⊥`, `g.1` is uniquely determined by `g.2`, defining a surjective hom `φ : H' →* H`.
  have huniq : ∀ (a₁ a₂ b : Equiv.Perm (Fin 3)),
      (a₁, b) ∈ G_joint → (a₂, b) ∈ G_joint → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2
    have hdiff : (a₁ * a₂⁻¹, (1 : Equiv.Perm (Fin 3))) ∈ G_joint := by
      have := G_joint.mul_mem h1 (G_joint.inv_mem h2)
      simpa using this
    have hmem : a₁ * a₂⁻¹ ∈ N := hdiff
    rw [hNbot] at hmem
    exact mul_inv_eq_one.mp hmem
  let φ : H' →* H :=
    { toFun := fun b =>
        ⟨Classical.choose (hsurj2 b.1 b.2),
          (hsub _ (Classical.choose_spec (hsurj2 b.1 b.2))).1⟩
      map_one' := Subtype.ext (huniq _ 1 1 (Classical.choose_spec (hsurj2 1 H'.one_mem)) G_joint.one_mem)
      map_mul' := fun b₁ b₂ => Subtype.ext (by
        have h1 := Classical.choose_spec (hsurj2 b₁.1 b₁.2)
        have h2 := Classical.choose_spec (hsurj2 b₂.1 b₂.2)
        have h12 := Classical.choose_spec (hsurj2 (b₁.1 * b₂.1) (H'.mul_mem b₁.2 b₂.2))
        exact huniq _ _ (b₁.1 * b₂.1) h12 (by simpa using G_joint.mul_mem h1 h2)) }
  have hφ_eq : ∀ x (hx : x ∈ G_joint), (⟨x.1, (hsub x hx).1⟩ : H) = φ ⟨x.2, (hsub x hx).2⟩ := by
    intro x hx
    exact Subtype.ext (huniq x.1 _ x.2 hx (Classical.choose_spec (hsurj2 x.2 (hsub x hx).2)))
  have hφ_surj : Function.Surjective φ := by
    intro a
    obtain ⟨b, hab⟩ := hsurj1 a.1 a.2
    exact ⟨⟨b, (hsub (a.1, b) hab).2⟩, (hφ_eq (a.1, b) hab).symm⟩
  -- Compare cardinalities of `H` and `H'`: `3 ∣ |H|`, `|H| ∣ |H'|`, `|H'| ≤ 6`.
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hH_3dvd : 3 ∣ Nat.card H := by
    obtain ⟨g, hgH, hg3⟩ := h3
    have h1 : orderOf (⟨g, hgH⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
    have h2 : orderOf (⟨g, hgH⟩ : H) = orderOf g := (Subgroup.orderOf_coe (⟨g, hgH⟩ : H)).symm
    rwa [h2, hg3] at h1
  have hH_le : Nat.card H ≤ 6 := by
    rw [← h6]; exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hH'_le : Nat.card H' ≤ 6 := by
    rw [← h6]; exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hidx_eq : φ.ker.index = Nat.card H := by
    have e := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
    rw [Subgroup.index, Nat.card_congr e.toEquiv]
  have hmul_card : Nat.card φ.ker * Nat.card H = Nat.card H' := by
    have := Subgroup.card_mul_index φ.ker
    rwa [hidx_eq] at this
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hH_cases : Nat.card H = 3 ∨ Nat.card H = 6 := by
    rcases hH_3dvd with ⟨k, hk⟩
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> omega
  have hker_pos : 0 < Nat.card φ.ker := Nat.card_pos
  by_cases hker1 : Nat.card φ.ker = 1
  · -- `φ` is injective (and surjective), hence an isomorphism `H' ≃* H`, contradicting `hnograph`!
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro b hb
      have hbot : φ.ker = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        let _ : Fintype φ.ker := Fintype.ofFinite φ.ker
        have hle : Fintype.card φ.ker ≤ 1 := by
          rw [← Nat.card_eq_fintype_card]; exact hker1.le
        have : Subsingleton φ.ker := Fintype.card_le_one_iff_subsingleton.mp hle
        exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : φ.ker) 1)
      have : b ∈ φ.ker := hb
      rw [hbot] at this
      exact this
    exact hnograph ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ_eq⟩
  · -- Only remaining case: `|H| = 3`, `|φ.ker| = 2`, `|H'| = 6` (`H' = ⊤`), giving an index-3 normal subgroup of `S_3`!
    have hker_ge2 : 2 ≤ Nat.card φ.ker := by omega
    have hH3 : Nat.card H = 3 := by
      rcases hH_cases with h3' | h6'
      · exact h3'
      · nlinarith
    have hH'6 : Nat.card H' = 6 := by nlinarith
    have hH'top : H' = ⊤ := Subgroup.eq_top_of_card_eq H' (by rw [hH'6, h6])
    let K : Subgroup (Equiv.Perm (Fin 3)) := φ.ker.map H'.subtype
    have hKnorm : K.Normal := ⟨fun n hn g => by
      rcases hn with ⟨x, hx, rfl⟩
      have hgH' : g ∈ H' := by rw [hH'top]; trivial
      have hconj : (⟨g, hgH'⟩ : H') * x * (⟨g, hgH'⟩ : H')⁻¹ ∈ φ.ker :=
        Subgroup.Normal.conj_mem (MonoidHom.normal_ker φ) x hx ⟨g, hgH'⟩
      exact ⟨_, hconj, rfl⟩⟩
    have hKcard : Nat.card K = Nat.card φ.ker := by
      refine Nat.card_congr
        { toFun := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
          invFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2
          right_inv := fun x => Subtype.ext (Subtype.ext
            (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : x.1.1 ∈ K)).2) }
    have hKidx : K.index = 3 := by
      have hmulK := Subgroup.card_mul_index K
      rw [hKcard, h6] at hmulK
      have hker2 : Nat.card φ.ker = 2 := by rw [hH3, hH'6] at hmul_card; omega
      rw [hker2] at hmulK
      omega
    exact s3_no_index_three_normal K hKidx

/-! ### 2. Section 14.2: Inductive `(S_3)^N` Generation and Union Bound (14.1) -/

/-- Any subgroup of `S_3` containing a 3-cycle and a transposition equals `⊤`. -/
theorem s3_eq_top_of_three_cycle_and_transposition (H : Subgroup (Equiv.Perm (Fin 3)))
    (c t : Equiv.Perm (Fin 3)) (hc : c ∈ H) (ht : t ∈ H)
    (hc3 : orderOf c = 3) (ht2 : orderOf t = 2) :
    H = ⊤ := by
  let _ : Fintype H := Fintype.ofFinite H
  have h3 : 3 ∣ Fintype.card H := by
    have h1 : orderOf (⟨c, hc⟩ : H) ∣ Fintype.card H := orderOf_dvd_card
    have h2 : orderOf (⟨c, hc⟩ : H) = orderOf c := (Subgroup.orderOf_coe (⟨c, hc⟩ : H)).symm
    rwa [h2, hc3] at h1
  have h2 : 2 ∣ Fintype.card H := by
    have h1 : orderOf (⟨t, ht⟩ : H) ∣ Fintype.card H := orderOf_dvd_card
    have h2' : orderOf (⟨t, ht⟩ : H) = orderOf t := (Subgroup.orderOf_coe (⟨t, ht⟩ : H)).symm
    rwa [h2', ht2] at h1
  have h6 : 6 ∣ Fintype.card H := (by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd h3 h2
  have hle : Fintype.card H ≤ 6 := by
    calc Fintype.card H ≤ Fintype.card (Equiv.Perm (Fin 3)) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = 6 := by decide
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have heq : Fintype.card H = 6 := Nat.le_antisymm hle (Nat.le_of_dvd hpos h6)
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card]
  decide

/-- Inductive product step for §14.2: a subgroup `H ≤ G × K` that surjects onto `G` and contains
`{1} × K` equals `⊤`. -/
theorem prod_eq_top_of_surj_fst_and_snd_le {G K : Type*} [Group G] [Group K]
    (H : Subgroup (G × K))
    (hsurj : Function.Surjective (fun x : H => x.1.1))
    (hsnd : ∀ k : K, ((1 : G), k) ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff]
  intro ⟨g, k⟩ _
  obtain ⟨⟨⟨_, k'⟩, hgk'⟩, rfl⟩ := hsurj g
  have hmul := H.mul_mem hgk' (hsnd (k'⁻¹ * k))
  simpa using hmul

/-- Section 14.2 exact counts in `S_3`: out of 6 elements, 4 are not 3-cycles (`2/3`),
and 5 are not the identity (`5/6`). -/
theorem s3_not_isOrd3_card :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ isOrd3 σ)).card = 4 := by decide

theorem s3_not_three_cycle_card :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => orderOf σ ≠ 3)).card = 4 := by
  have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => orderOf σ ≠ 3) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => ¬ isOrd3 σ) := by
    ext σ; simp [orderOf_eq_three_iff_isOrd3]
  rw [heq, s3_not_isOrd3_card]

theorem s3_not_one_card :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ ≠ 1)).card = 5 := by decide

/-- Section 14.2 failure count in `(S_3)^N`: the number of `N`-tuples in `S_3` failing to contain
both a 3-cycle and the identity is at most `4^N + 5^N` (out of `6^N`), so the failure fraction is
at most `(2/3)^N + (5/6)^N`. -/
theorem s3_tuple_failure_fraction_le (N : ℕ) :
    let bad := Finset.univ.filter (fun x : Fin N → Equiv.Perm (Fin 3) =>
      (∀ i, orderOf (x i) ≠ 3) ∨ (∀ i, x i ≠ 1))
    (bad.card : ℝ) / (6 ^ N : ℝ) ≤ (2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N := by
  intro bad
  let bad3 := Finset.univ.filter (fun x : Fin N → Equiv.Perm (Fin 3) => ∀ i, orderOf (x i) ≠ 3)
  let bad1 := Finset.univ.filter (fun x : Fin N → Equiv.Perm (Fin 3) => ∀ i, x i ≠ 1)
  have hsub : bad ⊆ bad3 ∪ bad1 := by
    intro x hx
    simp only [bad, bad3, bad1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  have hcard3 : bad3.card = 4 ^ N := by
    have heq : bad3 = Fintype.piFinset (fun _ : Fin N =>
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => orderOf σ ≠ 3)) := by
      ext x; simp [bad3, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      s3_not_three_cycle_card]
  have hcard1 : bad1.card = 5 ^ N := by
    have heq : bad1 = Fintype.piFinset (fun _ : Fin N =>
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ ≠ 1)) := by
      ext x; simp [bad1, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      s3_not_one_card]
  have hcard_le : bad.card ≤ 4 ^ N + 5 ^ N := by
    calc bad.card ≤ (bad3 ∪ bad1).card := Finset.card_le_card hsub
      _ ≤ bad3.card + bad1.card := Finset.card_union_le _ _
      _ = 4 ^ N + 5 ^ N := by rw [hcard3, hcard1]
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ N := by positivity
  calc (bad.card : ℝ) / (6 ^ N : ℝ)
      ≤ ((4 ^ N + 5 ^ N : ℕ) : ℝ) / (6 ^ N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) h6pos.le
    _ = (4 : ℝ) ^ N / (6 : ℝ) ^ N + (5 : ℝ) ^ N / (6 : ℝ) ^ N := by
        push_cast; rw [add_div]
    _ = (2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N := by
        rw [← div_pow, ← div_pow]
        norm_num

/-- Equation (14.1): for any `h : ℕ`, `h * ((2/3)^N + (5/6)^N) → 0` as `N → ∞`, so for any
`ε > 0` there exists `N` with `h * ((2/3)^N + (5/6)^N) < ε` (in particular `< 1`). -/
theorem tendsto_union_bound_zero (h : ℕ) :
    Tendsto (fun N : ℕ => (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun N : ℕ => (5 / 6 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  simpa using hsum.const_mul (h : ℝ)

theorem exists_N_union_bound_lt (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) < ε := by
  have hlim := tendsto_union_bound_zero h
  have hev := (Metric.tendsto_atTop.mp hlim) ε hε
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, ?_⟩
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact hdist

/-! ### 3. Section 14.3: Cycle-Product Uniformity in `(S_3)^{hN}` for Arbitrary Residue Degree `f` -/

/-- Ordered product of `f` elements `g : Fin f → G` in a group `G`. -/
def finOrderedProd {G : Type*} [Group G] : ∀ {f : ℕ}, (Fin f → G) → G
  | 0, _ => 1
  | _ + 1, g => g 0 * finOrderedProd (fun i => g i.succ)

/-- Section 14.3 cycle-product uniformity lemma: for any finite group `G`, any cycle length `f ≥ 1`,
any fixed coset lifts `a : Fin f → G`, and any target `t : G`, the number of tuples `x : Fin f → G`
whose returning cycle product `∏_{i < f} (a i * x i)` equals `t` is EXACTLY `|G|^(f - 1)`!
Hence the returning permutation around a cycle of length `f` is UNIFORM on `G`. -/
theorem cycle_product_fiber_card {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ∀ (f : ℕ) (a : Fin (f + 1) → G) (t : G),
      (Finset.univ.filter (fun x : Fin (f + 1) → G =>
        finOrderedProd (fun i => a i * x i) = t)).card = (Fintype.card G) ^ f := by
  intro f a t
  let S := Finset.univ.filter (fun x : Fin (f + 1) → G =>
    finOrderedProd (fun i => a i * x i) = t)
  let tailProd (y : Fin f → G) : G := finOrderedProd (fun i : Fin f => a i.succ * y i)
  let mkTuple (y : Fin f → G) : Fin (f + 1) → G :=
    Fin.cons ((a 0)⁻¹ * t * (tailProd y)⁻¹) y
  have hmk_mem : ∀ y : Fin f → G,
      finOrderedProd (fun i => a i * mkTuple y i) = t := by
    intro y
    change a 0 * ((a 0)⁻¹ * t * (tailProd y)⁻¹) * tailProd y = t
    group
  have hcard_eq : Fintype.card (Fin f → G) = Fintype.card S := by
    let phi : (Fin f → G) → S := fun y =>
      ⟨mkTuple y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_mem y⟩⟩
    refine Fintype.card_of_bijective (f := phi) ⟨?_, ?_⟩
    · intro y₁ y₂ h
      have hv : mkTuple y₁ = mkTuple y₂ := congr_arg Subtype.val h
      ext i
      have hi := congr_fun hv i.succ
      simpa [mkTuple] using hi
    · rintro ⟨x, hx⟩
      have hx' : finOrderedProd (fun i => a i * x i) = t := (Finset.mem_filter.mp hx).2
      refine ⟨fun i => x i.succ, Subtype.ext ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => rfl) i
      change (a 0)⁻¹ * t * (tailProd (fun j => x j.succ))⁻¹ = x 0
      have h0 : a 0 * x 0 * tailProd (fun j => x j.succ) = t := hx'
      rw [← h0]
      group
  rw [show S.card = Fintype.card S from (Fintype.card_coe S).symm, ← hcard_eq,
      Fintype.card_fun, Fintype.card_fin]

/-- Section 14.3, single-cycle multi-column failure bound:
for a cycle of length `f + 1` and `N` independent `S_3`-columns, the fraction of
`x : Fin N → Fin (f + 1) → S_3` whose `N` returning cycle products fail to contain both a
3-cycle and the identity is at most `(2/3)^N + (5/6)^N`. -/
theorem cycle_multi_column_failure_fraction_le (f N : ℕ)
    (a : Fin N → Fin (f + 1) → Equiv.Perm (Fin 3)) :
    let ret (x : Fin N → Fin (f + 1) → Equiv.Perm (Fin 3)) (col : Fin N) : Equiv.Perm (Fin 3) :=
      finOrderedProd (fun i => a col i * x col i)
    let bad := Finset.univ.filter (fun x : Fin N → Fin (f + 1) → Equiv.Perm (Fin 3) =>
      (∀ col, orderOf (ret x col) ≠ 3) ∨ (∀ col, ret x col ≠ 1))
    (bad.card : ℝ) / ((6 ^ (f + 1)) ^ N : ℝ) ≤ (2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N := by
  intro ret bad
  let bad3 := Finset.univ.filter (fun x : Fin N → Fin (f + 1) → Equiv.Perm (Fin 3) =>
    ∀ col, orderOf (ret x col) ≠ 3)
  let bad1 := Finset.univ.filter (fun x : Fin N → Fin (f + 1) → Equiv.Perm (Fin 3) =>
    ∀ col, ret x col ≠ 1)
  have hsub : bad ⊆ bad3 ∪ bad1 := fun x hx => by
    simp only [bad, bad3, bad1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  have hcol_card : ∀ (col : Fin N) (P : Equiv.Perm (Fin 3) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
        P (finOrderedProd (fun i => a col i * y i)))).card =
      (Finset.univ.filter P).card * 6 ^ f := by
    intro col P _
    have hbi : (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
        P (finOrderedProd (fun i => a col i * y i)))).card =
        ∑ t ∈ Finset.univ.filter P,
          (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
            finOrderedProd (fun i => a col i * y i) = t)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    rw [hbi]
    have hconst : ∀ t ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
          finOrderedProd (fun i => a col i * y i) = t)).card = 6 ^ f := fun t _ => by
      simpa [show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide] using
        cycle_product_fiber_card f (a col) t
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard3 : bad3.card = (4 * 6 ^ f) ^ N := by
    have heq : bad3 = Fintype.piFinset (fun col : Fin N =>
        Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
          orderOf (finOrderedProd (fun i => a col i * y i)) ≠ 3)) := by
      ext x; simp [bad3, ret, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    have hterm : ∀ col : Fin N,
        (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
          orderOf (finOrderedProd (fun i => a col i * y i)) ≠ 3)).card = 4 * 6 ^ f := fun col => by
      rw [hcol_card col (fun σ => orderOf σ ≠ 3), s3_not_three_cycle_card]
    simp [hterm]
  have hcard1 : bad1.card = (5 * 6 ^ f) ^ N := by
    have heq : bad1 = Fintype.piFinset (fun col : Fin N =>
        Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
          finOrderedProd (fun i => a col i * y i) ≠ 1)) := by
      ext x; simp [bad1, ret, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    have hterm : ∀ col : Fin N,
        (Finset.univ.filter (fun y : Fin (f + 1) → Equiv.Perm (Fin 3) =>
          finOrderedProd (fun i => a col i * y i) ≠ 1)).card = 5 * 6 ^ f := fun col => by
      rw [hcol_card col (fun σ => σ ≠ 1), s3_not_one_card]
    simp [hterm]
  have hcard_le : bad.card ≤ (4 * 6 ^ f) ^ N + (5 * 6 ^ f) ^ N := by
    calc bad.card ≤ (bad3 ∪ bad1).card := Finset.card_le_card hsub
      _ ≤ bad3.card + bad1.card := Finset.card_union_le _ _
      _ = (4 * 6 ^ f) ^ N + (5 * 6 ^ f) ^ N := by rw [hcard3, hcard1]
  have hden_pos : (0 : ℝ) < ((6 ^ (f + 1)) ^ N : ℝ) := by positivity
  calc (bad.card : ℝ) / ((6 ^ (f + 1)) ^ N : ℝ)
      ≤ (((4 * 6 ^ f) ^ N + (5 * 6 ^ f) ^ N : ℕ) : ℝ) / ((6 ^ (f + 1)) ^ N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hden_pos.le
    _ = ((4 * 6 ^ f : ℝ) / (6 ^ (f + 1) : ℝ)) ^ N +
        ((5 * 6 ^ f : ℝ) / (6 ^ (f + 1) : ℝ)) ^ N := by
        push_cast; rw [add_div, ← div_pow, ← div_pow]
    _ = (2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N := by
        have h6f : (6 : ℝ) ^ f ≠ 0 := by positivity
        have h4 : (4 * (6 : ℝ) ^ f) / (6 : ℝ) ^ (f + 1) = 2 / 3 := by
          rw [pow_succ]; field_simp [h6f]; ring
        have h5 : (5 * (6 : ℝ) ^ f) / (6 : ℝ) ^ (f + 1) = 5 / 6 := by
          rw [pow_succ]; field_simp [h6f]
        rw [h4, h5]

/-- Section 14.3, single-`σ` fiber union bound across all `h` embeddings of `K ↪ M`:
given `h` rows and `N` columns of independent uniform `S_3`-elements `x : Fin h → Fin N → S_3`,
if for each row `r : Fin h` the `σ`-orbit `orb r : Fin (f r + 1) → Fin h` is injective, then
the fraction of `x` failing to certify SOME row `r` (via the returning cycle products
`∏_{i ≤ f r} (a r col i * x (orb r i) col)`) is AT MOST `h * ((2/3)^N + (5/6)^N)`! -/
theorem galois_fiber_cycle_failure_fraction_le (h N : ℕ)
    (f : Fin h → ℕ)
    (orb : (r : Fin h) → Fin (f r + 1) → Fin h)
    (horb_inj : ∀ r : Fin h, Function.Injective (orb r))
    (a : (r : Fin h) → Fin N → Fin (f r + 1) → Equiv.Perm (Fin 3)) :
    let ret (x : Fin h → Fin N → Equiv.Perm (Fin 3)) (r : Fin h) (col : Fin N) :
        Equiv.Perm (Fin 3) :=
      finOrderedProd (fun i => a r col i * x (orb r i) col)
    let bad := Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
      ∃ r : Fin h, (∀ col, orderOf (ret x r col) ≠ 3) ∨ (∀ col, ret x r col ≠ 1))
    (bad.card : ℝ) / ((6 ^ N) ^ h : ℝ) ≤
      (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) := by
  classical
  intro ret bad
  let badRow (r : Fin h) := Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
    (∀ col, orderOf (ret x r col) ≠ 3) ∨ (∀ col, ret x r col ≠ 1))
  have hsub : bad ⊆ Finset.univ.biUnion badRow := by
    intro x hx
    simp only [bad, badRow, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  -- For each row `r`, split `Fin h` into `S_r = range (orb r)` (size `f r + 1`) and its complement!
  have hrow_le : ∀ r : Fin h,
      ((badRow r).card : ℝ) / ((6 ^ N) ^ h : ℝ) ≤ (2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N := by
    intro r
    let S : Finset (Fin h) := Finset.univ.image (orb r)
    let C : Finset (Fin h) := Finset.univ \ S
    have hScard : S.card = f r + 1 := by
      rw [Finset.card_image_of_injective _ (horb_inj r), Finset.card_univ, Fintype.card_fin]
    have hCcard : C.card + (f r + 1) = h := by
      have h1 : C.card + S.card = (Finset.univ : Finset (Fin h)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [hScard, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    -- Decompose `x : Fin h → Fin N → S_3` into `(x_orb, x_rest)` where
    -- `x_orb : Fin N → Fin (f r + 1) → S_3` and `x_rest : {t : Fin h // t ∈ C} → Fin N → S_3`.
    let badOrb := Finset.univ.filter (fun y : Fin N → Fin (f r + 1) → Equiv.Perm (Fin 3) =>
      (∀ col, orderOf (finOrderedProd (fun i => a r col i * y col i)) ≠ 3) ∨
      (∀ col, finOrderedProd (fun i => a r col i * y col i) ≠ 1))
    -- Bijection between `badRow r` and `badOrb × ({t : Fin h // t ∈ C} → Fin N → S_3)`
    let toProd : (Fin h → Fin N → Equiv.Perm (Fin 3)) →
        (Fin N → Fin (f r + 1) → Equiv.Perm (Fin 3)) ×
        ({t : Fin h // t ∈ C} → Fin N → Equiv.Perm (Fin 3)) :=
      fun x => (fun col i => x (orb r i) col, fun t col => x t.1 col)
    have htoProd_inj : Function.Injective toProd := by
      intro x₁ x₂ hEq
      have h1 := congr_arg Prod.fst hEq
      have h2 := congr_arg Prod.snd hEq
      funext t col
      by_cases ht : t ∈ S
      · rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
        exact congr_fun (congr_fun h1 col) i
      · have htC : t ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
        exact congr_fun (congr_fun h2 ⟨t, htC⟩) col
    have htoProd_surj : Function.Surjective toProd := by
      rintro ⟨y, z⟩
      refine ⟨fun t col =>
        if ht : t ∈ S then y col (Classical.choose (Finset.mem_image.mp ht))
        else z ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩ col, ?_⟩
      refine Prod.ext (funext fun col => funext fun i => ?_) (funext fun t => funext fun col => ?_)
      · have hiS : orb r i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        simp only [toProd, hiS, dite_true]
        have hch := (Classical.choose_spec (Finset.mem_image.mp hiS)).2
        rw [horb_inj r hch]
      · have htnotS : t.1 ∉ S := (Finset.mem_sdiff.mp t.2).2
        simp only [toProd, htnotS, dite_false]
    let e := Equiv.ofBijective toProd ⟨htoProd_inj, htoProd_surj⟩
    have hcard_row : (badRow r).card = badOrb.card * (6 ^ N) ^ C.card := by
      have hcard_prod : Fintype.card ({t : Fin h // t ∈ C} → Fin N → Equiv.Perm (Fin 3)) =
          (6 ^ N) ^ C.card := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
            show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide]
      rw [← hcard_prod, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [badRow, ret, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hfst : (e (e.symm p)).1 = p.1 := congr_arg Prod.fst (e.apply_symm_apply p)
        have hval : ∀ col i, (e.symm p) (orb r i) col = p.1 col i := fun col i =>
          congr_fun (congr_fun hfst col) i
        simp only [badRow, ret, Finset.mem_filter, Finset.mem_univ, true_and, hval]
        exact hp1
    have hpow_split : ((6 ^ N) ^ h : ℝ) = ((6 ^ (f r + 1)) ^ N : ℝ) * ((6 ^ N) ^ C.card : ℝ) := by
      have hnat : (6 ^ N) ^ h = (6 ^ (f r + 1)) ^ N * (6 ^ N) ^ C.card := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        nlinarith [hCcard]
      exact_mod_cast hnat
    rw [hcard_row, Nat.cast_mul, hpow_split]
    have hcastC : (((6 ^ N) ^ C.card : ℕ) : ℝ) = ((6 : ℝ) ^ N) ^ C.card := by push_cast; rfl
    rw [hcastC]
    have hCpos : ((6 : ℝ) ^ N) ^ C.card ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hCpos]
    exact cycle_multi_column_failure_fraction_le (f r) N (a r)
  have hcard_union : (bad.card : ℝ) ≤ ∑ r : Fin h, ((badRow r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hden_pos : (0 : ℝ) < ((6 ^ N) ^ h : ℝ) := by positivity
  calc (bad.card : ℝ) / ((6 ^ N) ^ h : ℝ)
      ≤ (∑ r : Fin h, ((badRow r).card : ℝ)) / ((6 ^ N) ^ h : ℝ) :=
        div_le_div_of_nonneg_right hcard_union hden_pos.le
    _ = ∑ r : Fin h, ((badRow r).card : ℝ) / ((6 ^ N) ^ h : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ _r : Fin h, ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) :=
        Finset.sum_le_sum fun r _ => hrow_le r
    _ = (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Section 14.3, full Galois group `Gal(L_N / ℚ)` failure fraction bound:
averaging `galois_fiber_cycle_failure_fraction_le` over every coset `σ ∈ Q` (`Gal(M / ℚ)`)
proves that the global Chebotarev failure fraction in `Q × (Fin h → Fin N → S_3)` is at most
`h * ((2/3)^N + (5/6)^N)` for every `N : ℕ`! -/
theorem galois_full_group_cycle_failure_fraction_le {Q : Type*} [Fintype Q] [Nonempty Q]
    (h N : ℕ)
    (f : Q → Fin h → ℕ)
    (orb : (σ : Q) → (r : Fin h) → Fin (f σ r + 1) → Fin h)
    (horb_inj : ∀ (σ : Q) (r : Fin h), Function.Injective (orb σ r))
    (a : (σ : Q) → (r : Fin h) → Fin N → Fin (f σ r + 1) → Equiv.Perm (Fin 3)) :
    let ret (σ : Q) (x : Fin h → Fin N → Equiv.Perm (Fin 3)) (r : Fin h) (col : Fin N) :
        Equiv.Perm (Fin 3) :=
      finOrderedProd (fun i => a σ r col i * x (orb σ r i) col)
    let bad := Finset.univ.filter (fun p : Q × (Fin h → Fin N → Equiv.Perm (Fin 3)) =>
      ∃ r : Fin h, (∀ col, orderOf (ret p.1 p.2 r col) ≠ 3) ∨ (∀ col, ret p.1 p.2 r col ≠ 1))
    (bad.card : ℝ) / ((Fintype.card Q : ℝ) * ((6 ^ N) ^ h : ℝ)) ≤
      (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) := by
  classical
  intro ret bad
  let badFiber (σ : Q) := Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
    ∃ r : Fin h, (∀ col, orderOf (ret σ x r col) ≠ 3) ∨ (∀ col, ret σ x r col ≠ 1))
  have hcard_sum : bad.card = ∑ σ : Q, (badFiber σ).card := by
    let pairEmb (σ : Q) : (Fin h → Fin N → Equiv.Perm (Fin 3)) ↪
        Q × (Fin h → Fin N → Equiv.Perm (Fin 3)) :=
      ⟨fun x => (σ, x), fun _ _ h => congr_arg Prod.snd h⟩
    have hbi : bad = Finset.univ.biUnion (fun σ : Q => (badFiber σ).map (pairEmb σ)) := by
      ext ⟨σ, x⟩
      simp only [bad, badFiber, pairEmb, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h
        exact ⟨σ, x, h, rfl⟩
      · rintro ⟨σ', x', h, hEq⟩
        cases hEq
        exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ => Finset.card_map _
    · intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨x₂, _, hEq⟩
      exact hne (congr_arg Prod.fst hEq).symm
  have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hHpos : (0 : ℝ) < ((6 ^ N) ^ h : ℝ) := by positivity
  rw [hcard_sum, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ σ : Q,
      ((badFiber σ).card : ℝ) / ((Fintype.card Q : ℝ) * ((6 ^ N) ^ h : ℝ)) ≤
        ((h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N)) / (Fintype.card Q : ℝ) := by
    intro σ
    rw [div_mul_eq_div_div, div_right_comm]
    exact div_le_div_of_nonneg_right
      (galois_fiber_cycle_failure_fraction_le h N (f σ) (orb σ) (horb_inj σ) (a σ)) hQpos.le
  calc ∑ σ : Q, ((badFiber σ).card : ℝ) / ((Fintype.card Q : ℝ) * ((6 ^ N) ^ h : ℝ))
      ≤ ∑ _σ : Q, ((h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N)) / (Fintype.card Q : ℝ) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card Q : ℝ) *
        (((h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N)) / (Fintype.card Q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (h : ℝ) * ((2 / 3 : ℝ) ^ N + (5 / 6 : ℝ) ^ N) := mul_div_cancel₀ _ hQpos.ne'

/-- Section 14.2, existence of a simultaneously certifying element across all `h` embeddings
(Equation (14.1)): for any `h ≥ 1`, there exists `N` and `x : Fin h → Fin N → S_3` such that
EVERY row `r : Fin h` contains both a 3-cycle and `1`! -/
theorem exists_certifying_tuple_all_embeddings (h : ℕ) :
    ∃ (N : ℕ) (x : Fin h → Fin N → Equiv.Perm (Fin 3)),
      ∀ r : Fin h, (∃ col : Fin N, orderOf (x r col) = 3) ∧ (∃ col : Fin N, x r col = 1) := by
  classical
  obtain ⟨N, hN⟩ := exists_N_union_bound_lt h (by norm_num : (0 : ℝ) < 1)
  have hfrac := galois_fiber_cycle_failure_fraction_le h N (fun _ => 0)
    (fun r _ => r) (fun _ a b _ => Fin.ext (by omega)) (fun _ _ _ => 1)
  have hlt1 : ((Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
      ∃ r : Fin h, (∀ col, orderOf (finOrderedProd (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)) * x r col)) ≠ 3) ∨
        (∀ col, finOrderedProd (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)) * x r col) ≠ 1))).card : ℝ) /
      ((6 ^ N) ^ h : ℝ) < 1 := lt_of_le_of_lt hfrac hN
  have hden_pos : (0 : ℝ) < ((6 ^ N) ^ h : ℝ) := by positivity
  have hlt_card : (Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
      ∃ r : Fin h, (∀ col, orderOf (x r col) ≠ 3) ∨ (∀ col, x r col ≠ 1))).card <
      Fintype.card (Fin h → Fin N → Equiv.Perm (Fin 3)) := by
    have hcard_univ : Fintype.card (Fin h → Fin N → Equiv.Perm (Fin 3)) = (6 ^ N) ^ h := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide]
    rw [hcard_univ]
    have hsimp : ∀ (x : Fin h → Fin N → Equiv.Perm (Fin 3)) (r : Fin h) (col : Fin N),
        finOrderedProd (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)) * x r col) = x r col := by
      intro x r col; change (1 : Equiv.Perm (Fin 3)) * x r col * 1 = x r col; simp
    have hbad_eq : Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
        ∃ r : Fin h, (∀ col, orderOf (finOrderedProd (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)) * x r col)) ≠ 3) ∨
          (∀ col, finOrderedProd (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)) * x r col) ≠ 1)) =
      Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
        ∃ r : Fin h, (∀ col, orderOf (x r col) ≠ 3) ∨ (∀ col, x r col ≠ 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsimp]
    have h1 := (div_lt_one hden_pos).mp hlt1
    rw [hbad_eq] at h1
    exact_mod_cast h1
  have hex : ∃ x : Fin h → Fin N → Equiv.Perm (Fin 3),
      x ∉ Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
        ∃ r : Fin h, (∀ col, orderOf (x r col) ≠ 3) ∨ (∀ col, x r col ≠ 1)) := by
    by_contra hall
    push Not at hall
    have heq : Finset.univ.filter (fun x : Fin h → Fin N → Equiv.Perm (Fin 3) =>
        ∃ r : Fin h, (∀ col, orderOf (x r col) ≠ 3) ∨ (∀ col, x r col ≠ 1)) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨x, hx⟩ := hex
  refine ⟨N, x, fun r => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or, not_forall,
    not_not] at hx
  exact hx r

/-- Section 14.2, inductive `(S_3)^k` full-group theorem:
if a subgroup `H ≤ (Fin k → S_3)` satisfies at every step `m : Fin k` that its kernel on
coordinates `< m` contains a 3-cycle and a transposition at coordinate `m`, then `H = ⊤`! -/
theorem s3_pow_inductive_top :
    ∀ (k : ℕ) (H : Subgroup (Fin k → Equiv.Perm (Fin 3))),
      (∀ m : Fin k,
        (∃ g ∈ H, (∀ i : Fin k, i < m → g i = 1) ∧ orderOf (g m) = 3) ∧
        (∃ g ∈ H, (∀ i : Fin k, i < m → g i = 1) ∧ orderOf (g m) = 2)) →
      H = ⊤
  | 0, H, _ => by
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 := funext fun i => i.elim0
    rw [hx]
    exact H.one_mem
  | k + 1, H, hstep => by
    let proj : (Fin (k + 1) → Equiv.Perm (Fin 3)) →* (Fin k → Equiv.Perm (Fin 3)) :=
      { toFun := fun x i => x i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hproj_top : H.map proj = ⊤ := by
      apply s3_pow_inductive_top k (H.map proj)
      intro m
      obtain ⟨⟨g3, hg3H, hg3prev, hg3ord⟩, ⟨g2, hg2H, hg2prev, hg2ord⟩⟩ := hstep m.castSucc
      exact ⟨⟨proj g3, ⟨g3, hg3H, rfl⟩, fun i hi => hg3prev i.castSucc hi, hg3ord⟩,
             ⟨proj g2, ⟨g2, hg2H, rfl⟩, fun i hi => hg2prev i.castSucc hi, hg2ord⟩⟩
    let K : Subgroup (Equiv.Perm (Fin 3)) :=
      { carrier := {σ | ∃ g ∈ H, (∀ i : Fin k, g i.castSucc = 1) ∧ g (Fin.last k) = σ}
        one_mem' := ⟨1, H.one_mem, fun _ => rfl, rfl⟩
        mul_mem' := fun {a b} ⟨ga, hgaH, hga0, hgaL⟩ ⟨gb, hgbH, hgb0, hgbL⟩ =>
          ⟨ga * gb, H.mul_mem hgaH hgbH, fun i => by simp [hga0 i, hgb0 i],
            by simp [hgaL, hgbL]⟩
        inv_mem' := fun {a} ⟨ga, hgaH, hga0, hgaL⟩ =>
          ⟨ga⁻¹, H.inv_mem hgaH, fun i => by simp [hga0 i], by simp [hgaL]⟩ }
    obtain ⟨⟨g3, hg3H, hg3prev, hg3ord⟩, ⟨g2, hg2H, hg2prev, hg2ord⟩⟩ := hstep (Fin.last k)
    have hK_top : K = ⊤ :=
      s3_eq_top_of_three_cycle_and_transposition K (g3 (Fin.last k)) (g2 (Fin.last k))
        ⟨g3, hg3H, fun i => hg3prev i.castSucc (Fin.castSucc_lt_last i), rfl⟩
        ⟨g2, hg2H, fun i => hg2prev i.castSucc (Fin.castSucc_lt_last i), rfl⟩
        hg3ord hg2ord
    -- Combine surjectivity onto `Fin k → S_3` with `{1} × S_3 ≤ H` via `prod_eq_top_of_surj_fst_and_snd_le`!
    let splitEquiv : (Fin (k + 1) → Equiv.Perm (Fin 3)) ≃*
        ((Fin k → Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3)) :=
      { toFun := fun x => (proj x, x (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [proj]
        right_inv := fun ⟨u, s⟩ => by
          ext i
          · simp [proj]
          · simp
        map_mul' := fun _ _ => rfl }
    have hprod_top : H.map splitEquiv.toMonoidHom = ⊤ := by
      apply prod_eq_top_of_surj_fst_and_snd_le
      · intro u
        have hu : u ∈ H.map proj := by rw [hproj_top]; trivial
        rcases hu with ⟨g, hgH, rfl⟩
        exact ⟨⟨splitEquiv g, ⟨g, hgH, rfl⟩⟩, rfl⟩
      · intro s
        have hs : s ∈ K := by rw [hK_top]; trivial
        rcases hs with ⟨g, hgH, hg0, hgL⟩
        refine ⟨g, hgH, Prod.ext (funext hg0) hgL⟩
    rw [eq_top_iff]
    intro x _
    have hx : splitEquiv x ∈ H.map splitEquiv.toMonoidHom := by rw [hprod_top]; trivial
    rcases hx with ⟨y, hyH, hyx⟩
    rwa [← splitEquiv.injective hyx]

/-! ### 4. Density Lemmas: Natural Density 1 and Dirichlet Density 1 Intersection -/

/-- If the complement `{p | p.Prime} \ S` has upper natural density `≤ ε` for every `ε > 0`,
then `S` has natural density `1`! -/
theorem hasNaturalPrimeDensity_one_of_compl_upper_le
    (S : Set ℕ)
    (hcompl : ∀ ε : ℝ, 0 < ε → UpperNaturalPrimeDensityLe ({p : ℕ | Nat.Prime p ∧ p ∉ S}) ε) :
    HasNaturalPrimeDensity S 1 := by
  classical
  unfold HasNaturalPrimeDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hcompl (ε / 3) (by linarith) (ε / 3) (by linarith))
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hpi_eq : Nat.primeCounting N =
      (Finset.filter (fun p => Nat.Prime p) (Finset.Iic N)).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hIic : Finset.Iic N = Finset.range (N + 1) := by ext x; simp
    rw [hIic]
  have hpi_pos : 0 < Nat.primeCounting N := by
    rw [hpi_eq]
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN2, Nat.prime_two⟩⟩
  have hpi_rpos : (0 : ℝ) < (Nat.primeCounting N : ℝ) := Nat.cast_pos.mpr hpi_pos
  have hpart : primeCountIn S N + primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N =
      Nat.primeCounting N := by
    rw [hpi_eq]
    unfold primeCountIn
    have hdisj : Disjoint
        (Finset.filter (fun p => Nat.Prime p ∧ p ∈ S) (Finset.Iic N))
        (Finset.filter (fun p => Nat.Prime p ∧ p ∈ {q : ℕ | Nat.Prime q ∧ q ∉ S}) (Finset.Iic N)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hp1 hp2
      exact hp2.2.2.2 hp1.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Set.mem_ofPred_eq]
    by_cases hp : p ∈ S <;> tauto
  have hsum_div : (primeCountIn S N : ℝ) / (Nat.primeCounting N : ℝ) +
      (primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N : ℝ) / (Nat.primeCounting N : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self hpi_rpos.ne']
  have hle_compl : (primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N : ℝ) /
      (Nat.primeCounting N : ℝ) ≤ ε / 3 + ε / 3 := by
    have h0 := hN₀ N hN0
    have hcnt : @primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} (Classical.decPred _) N =
        primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N := by
      unfold primeCountIn; congr 1; ext p; simp
    simpa [hcnt] using h0
  have hnonneg_compl : (0 : ℝ) ≤ (primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N : ℝ) /
      (Nat.primeCounting N : ℝ) := by positivity
  rw [Real.dist_eq]
  have hdiff : (primeCountIn S N : ℝ) / (Nat.primeCounting N : ℝ) - 1 =
      -((primeCountIn {p : ℕ | Nat.Prime p ∧ p ∉ S} N : ℝ) / (Nat.primeCounting N : ℝ)) := by
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg_compl]
  linarith

/-- Monotonicity of natural prime density `1`: if `A ⊆ B` and `A` has natural prime density `1`,
then `B` also has natural prime density `1`. -/
theorem hasNaturalPrimeDensity_one_of_subset {A B : Set ℕ} (hAB : A ⊆ B)
    (hA : HasNaturalPrimeDensity A 1) : HasNaturalPrimeDensity B 1 := by
  classical
  unfold HasNaturalPrimeDensity at hA ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun N => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_le_card fun p hp => by
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hAB hp.2.2⟩)
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hpi_eq : Nat.primeCounting N =
        (Finset.filter (fun p => Nat.Prime p) (Finset.Iic N)).card := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      have hIic : Finset.Iic N = Finset.range (N + 1) := by ext x; simp
      rw [hIic]
    have hpi_pos : (0 : ℝ) < (Nat.primeCounting N : ℝ) := by
      rw [hpi_eq]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN2, Nat.prime_two⟩⟩)
    rw [div_le_one hpi_pos, hpi_eq]
    exact Nat.cast_le.mpr (Finset.card_le_card fun p hp => by
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩)

/-- Intersection of two Dirichlet density-1 sets of rational primes has Dirichlet density 1
(used in Theorem E(3) to intersect our natural-density-1 set with `[BLGGT, Prop 5.3.2]`). -/
theorem hasDirichletPrimeDensity_one_inter
    (S₁ S₂ : Set ℕ)
    (h1 : HasDirichletPrimeDensity S₁ 1)
    (h2 : HasDirichletPrimeDensity S₂ 1)
    (hsum_all : ∀ s : ℝ, 1 < s →
      Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} => (p.1 : ℝ) ^ (-s)))
    (hpos_all : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), 0 < allPrimesZetaSum s) :
    HasDirichletPrimeDensity (S₁ ∩ S₂) 1 := by
  classical
  have hbounds : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      primeZetaSum S₁ s / allPrimesZetaSum s + primeZetaSum S₂ s / allPrimesZetaSum s - 1 ≤
        primeZetaSum (S₁ ∩ S₂) s / allPrimesZetaSum s ∧
      primeZetaSum (S₁ ∩ S₂) s / allPrimesZetaSum s ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, hpos_all] with s hs hpos
    have hs1 : 1 < s := hs
    have hsumm := hsum_all s hs1
    have hind : ∀ T : Set ℕ,
        primeZetaSum T s =
          ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
            if p.1 ∈ T then (p.1 : ℝ) ^ (-s) else 0 := by
      intro T
      unfold primeZetaSum
      let A := {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}
      let S_T : Set A := {p | p.1 ∈ T}
      let e : {p : ℕ // Nat.Prime p ∧ p ∈ T} ≃ S_T :=
        { toFun := fun p => ⟨⟨p.1, p.2.1, trivial⟩, p.2.2⟩
          invFun := fun q => ⟨q.1.1, q.1.2.1, q.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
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
    have hle_all : primeZetaSum (S₁ ∩ S₂) s ≤ allPrimesZetaSum s := by
      rw [hind (S₁ ∩ S₂)]
      exact (hsumm_ind (S₁ ∩ S₂)).tsum_le_tsum
        (fun p => by split_ifs <;> [exact le_rfl; positivity]) hsumm
    have hge_inc : primeZetaSum S₁ s + primeZetaSum S₂ s ≤
        primeZetaSum (S₁ ∩ S₂) s + allPrimesZetaSum s := by
      rw [hind S₁, hind S₂, hind (S₁ ∩ S₂)]
      change (∑' p, _) + (∑' p, _) ≤ (∑' p, _) + ∑' p, _
      rw [← (hsumm_ind S₁).tsum_add (hsumm_ind S₂), ← (hsumm_ind (S₁ ∩ S₂)).tsum_add hsumm]
      refine ((hsumm_ind S₁).add (hsumm_ind S₂)).tsum_le_tsum (fun p => ?_)
        ((hsumm_ind (S₁ ∩ S₂)).add hsumm)
      by_cases h1p : p.1 ∈ S₁ <;> by_cases h2p : p.1 ∈ S₂
      · simp [h1p, h2p]
      · simp [h1p, h2p]
      · simp [h1p, h2p]
      · simp [h1p, h2p]; positivity
    constructor
    · rw [sub_le_iff_le_add]
      have h1' : (primeZetaSum S₁ s + primeZetaSum S₂ s) / allPrimesZetaSum s ≤
          (primeZetaSum (S₁ ∩ S₂) s + allPrimesZetaSum s) / allPrimesZetaSum s :=
        div_le_div_of_nonneg_right hge_inc hpos.le
      rw [add_div, add_div, div_self hpos.ne'] at h1'
      exact h1'
    · exact (div_le_one hpos).mpr hle_all
  have hlow : Tendsto
      (fun s : ℝ => primeZetaSum S₁ s / allPrimesZetaSum s +
        primeZetaSum S₂ s / allPrimesZetaSum s - 1) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- Pure Mathlib proof: for `s > 1`, `∑_p p^{-s}` is summable. -/
theorem allPrimesZetaSum_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} => (p.1 : ℝ) ^ (-s)) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hcomp : Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} =>
      ((p.1 : ℝ) ^ s)⁻¹) :=
    hnat.comp_injective (fun a b h => Subtype.ext h)
  refine hcomp.congr fun p => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg p.1)]

/-- Pure Mathlib proof: for `s > 1`, `allPrimesZetaSum s > 0`. -/
theorem allPrimesZetaSum_pos (s : ℝ) (hs : 1 < s) : 0 < allPrimesZetaSum s := by
  unfold allPrimesZetaSum primeZetaSum
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
  have hle : ((⟨2, Nat.prime_two, trivial⟩ : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}).1 : ℝ) ^ (-s) ≤
      ∑' p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)}, (p.1 : ℝ) ^ (-s) :=
    (allPrimesZetaSum_summable s hs).le_tsum ⟨2, Nat.prime_two, trivial⟩ (fun _ _ => by positivity)
  exact lt_of_lt_of_le (by simpa using h2) hle

/-- Pure Mathlib proof: `allPrimesZetaSum s → +∞` as `s → 1⁺` (from Euler's divergence
`Nat.Primes.not_summable_one_div`). -/
theorem allPrimesZetaSum_tendsto_atTop :
    Tendsto allPrimesZetaSum (𝓝[>] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  -- Since `∑_{p prime} (1 / p) = ∞`, some finite set `F` of primes has `∑_{p ∈ F} p⁻¹ > B`.
  have hnot : ¬ Summable (fun p : {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} => (p.1 : ℝ)⁻¹) := by
    intro hsum
    apply Nat.Primes.not_summable_one_div
    let e : Nat.Primes ≃ {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)} :=
      { toFun := fun p => ⟨p.1, p.2, trivial⟩
        invFun := fun q => ⟨q.1, q.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp := (Equiv.summable_iff e).mpr hsum
    exact hcomp.congr fun p => by
      change ((p : ℕ) : ℝ)⁻¹ = 1 / ((p : ℕ) : ℝ)
      rw [one_div]
  have hbig : ∃ F : Finset {p : ℕ // Nat.Prime p ∧ p ∈ (Set.univ : Set ℕ)},
      B < ∑ p ∈ F, (p.1 : ℝ)⁻¹ := by
    by_contra hbdd
    push Not at hbdd
    exact hnot (summable_of_sum_le (fun _ => by positivity) hbdd)
  obtain ⟨F, hFB⟩ := hbig
  have hcont : ContinuousAt (fun s : ℝ => ∑ p ∈ F, (p.1 : ℝ) ^ (-s)) 1 :=
    (continuous_finsetSum F fun p _ =>
      continuous_const.rpow continuous_neg fun _ =>
        Or.inl (Nat.cast_pos.mpr p.2.1.pos).ne').continuousAt
  have hat1 : (∑ p ∈ F, (p.1 : ℝ) ^ (-(1 : ℝ))) = ∑ p ∈ F, (p.1 : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.rpow_neg_one]
  have hev : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), B < ∑ p ∈ F, (p.1 : ℝ) ^ (-s) := by
    have hlt1 : B < (fun s : ℝ => ∑ p ∈ F, (p.1 : ℝ) ^ (-s)) 1 := by
      dsimp only; rwa [hat1]
    exact nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hlt1))
  filter_upwards [hev, self_mem_nhdsWithin] with s hsB hs1
  have hle : ∑ p ∈ F, (p.1 : ℝ) ^ (-s) ≤ allPrimesZetaSum s :=
    (allPrimesZetaSum_summable s hs1).sum_le_tsum F (fun _ _ => by positivity)
  exact le_trans hsB.le hle

end SympRank6.DensityCounting
