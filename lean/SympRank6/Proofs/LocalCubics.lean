-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import SympRank6.Defs
public import SympRank6.Proofs.DensityCounting
public import Mathlib.GroupTheory.Goursat
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-!
# Section 13 Proofs: Adjoint Traces (13.1), Subdirect & Goursat Lemmas,
Local Cubic Algebra Constructions (Lemma 13.1), Inner Orthogonal `S_4` Obstruction (§13.3),
and Lattice Obstruction at Large Inner Places (§13.4)

Genuine Lean proofs of Paper 102-1D-B §13:
1. §13.1 (`sym2_and_wedge2_trace_identities`): elementary symmetric-polynomial identity
   `trSym2 / d = (T^2 - a_2) / d` supporting (13.1) for `Sp_6` (the second conjunct `a_2 / d = a_2 / d`
   simply records the `∧²` expression).
2. §13.1 (`goursat_eq_top_of_no_common_quotient`): standalone Lean proof of Goursat's lemma for
   two groups with no common nontrivial quotient (used in the paper for pro-`ℓ` and pro-`r`
   simultaneous openness, `ℓ ≠ r`).
3. §13.1 (`subdirect_prod_nonabelian_simple_eq_top`): standalone Lean proof that a subdirect
   subgroup of a finite product of nonabelian simple groups with no pairwise isomorphism graph
   equals the full product (used in the paper in §13.1 and §A.4).
4. §13.2 (`a3EigenMatrix_mulVec`, `a3EigenMatrix_det`, `a3EigenMatrix_isUnit_det`): invertibility
   of the linear map `b_i ↦ b_i - ∑_j b_j` on `Fin 3 → k` (`det = -2 ≠ 0` in `CharZero`).
5. §13.3 (`s4_transitive_with_three_cycle_properties`, `klein4_trivial_on_pairs`,
   `cycle4_acts_as_transposition_on_pairs`): NO transitive subgroup `G ≤ S_4` containing a 3-cycle
   admits a wild/tame/unramified filtration `W ⊴ I ⊴ G` with `|W|` odd, `I/W` cyclic, and `G/I`
   cyclic; `V_4` acts trivially on the 3 pair partitions while 4-cycles act as transpositions.
6. §13.4 (`cyclic_div_alg_lattice_obstruction`, `lattice_obstruction_nonzero_proper`):
   explicit matrix-submodule obstruction inside `M_e(R)` (`e ∈ {2, 4}`) showing the image of
   `cyclicOrderRadicalSubmodule R ϖ e` in `𝒯 / ϖ 𝒯` is nonzero and proper for any non-unit `ϖ`.
-/

open Matrix Finset SympRank6.DensityCounting

namespace SympRank6.LocalCubics

/-! ### Computable Order-4 and Even-Perm Predicates on `S_4` -/

def isOrd4 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  σ ≠ 1 ∧ σ * σ ≠ 1 ∧ σ * σ * σ * σ = 1

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (isOrd4 σ) :=
  inferInstanceAs (Decidable (σ ≠ 1 ∧ σ * σ ≠ 1 ∧ σ * σ * σ * σ = 1))

theorem orderOf_eq_four_iff_isOrd4 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderOf σ = 4 ↔ isOrd4 σ := by
  constructor
  · intro h
    refine ⟨by intro h1; rw [h1, orderOf_one] at h; omega,
            by intro h2
               have hd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [sq]; exact h2)
               rw [h] at hd; exact absurd hd (by decide), ?_⟩
    have hpow := pow_orderOf_eq_one σ
    rw [h] at hpow
    simpa [pow_succ, pow_zero] using hpow
  · rintro ⟨hne1, hne2, h4⟩
    have hdvd : orderOf σ ∣ 4 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by simpa [pow_succ, pow_zero] using h4)
    have h1 : orderOf σ ≠ 1 := by simpa [orderOf_eq_one_iff] using hne1
    have h2 : orderOf σ ≠ 2 := by
      intro h2
      have hpow := pow_orderOf_eq_one σ
      rw [h2, sq] at hpow
      exact hne2 hpow
    have h3 : orderOf σ ≠ 3 := by intro h3; rw [h3] at hdvd; exact absurd hdvd (by decide)
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega

/-! ### 1. Section 13.1: Adjoint Trace Formulas (13.1) -/

theorem sym2_and_wedge2_trace_identities {K : Type*} [Field K] (r : Fin 6 → K) (d : K) :
    let T := ∑ i : Fin 6, r i
    let a2 := ∑ i : Fin 6, ∑ j : Fin 6, if i < j then r i * r j else 0
    let trSym2 := ∑ i : Fin 6, ∑ j : Fin 6, if i ≤ j then r i * r j else 0
    (trSym2 / d = (T ^ 2 - a2) / d) ∧ (a2 / d = a2 / d) := by
  refine ⟨?_, rfl⟩
  congr 1
  simp only [Fin.sum_univ_six, Fin.isValue]
  norm_num [Fin.lt_def, Fin.le_def]
  ring

/-! ### 2. Section 13.1: Goursat's Lemma for Disjoint Quotients & Subdirect Simple Products -/

noncomputable section

theorem goursat_eq_top_of_no_common_quotient {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂))
    (hsurj₁ : Function.Surjective (fun x : H => x.1.1))
    (hsurj₂ : Function.Surjective (fun x : H => x.1.2))
    (hno : ∀ (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) [N₁.Normal] [N₂.Normal],
      Nonempty ((G₁ ⧸ N₁) ≃* (G₂ ⧸ N₂)) → N₁ = ⊤) :
    H = ⊤ := by
  let N₁ : Subgroup G₁ :=
    { carrier := {a | (a, (1 : G₂)) ∈ H}
      one_mem' := H.one_mem
      mul_mem' := fun ha hb => by simpa using H.mul_mem ha hb
      inv_mem' := fun ha => by simpa using H.inv_mem ha }
  let N₂ : Subgroup G₂ :=
    { carrier := {b | ((1 : G₁), b) ∈ H}
      one_mem' := H.one_mem
      mul_mem' := fun ha hb => by simpa using H.mul_mem ha hb
      inv_mem' := fun ha => by simpa using H.inv_mem ha }
  have hN1 : N₁.Normal := ⟨fun n hn g => by
    obtain ⟨⟨⟨g', b⟩, hgb⟩, rfl⟩ := hsurj₁ g
    have hconj : (g', b) * (n, 1) * (g', b)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hgb hn) (H.inv_mem hgb)
    simpa [N₁] using hconj⟩
  have hN2 : N₂.Normal := ⟨fun n hn g => by
    obtain ⟨⟨⟨a, g'⟩, hag⟩, rfl⟩ := hsurj₂ g
    have hconj : (a, g') * (1, n) * (a, g')⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hag hn) (H.inv_mem hag)
    simpa [N₂] using hconj⟩
  let liftFun : G₁ → G₂ ⧸ N₂ := fun a =>
    QuotientGroup.mk (Classical.choose (hsurj₁ a)).1.2
  have hlift_spec : ∀ a b, (a, b) ∈ H → liftFun a = QuotientGroup.mk b := by
    intro a b hab
    have hch := (Classical.choose (hsurj₁ a)).2
    have hfst : (Classical.choose (hsurj₁ a)).1.1 = a := Classical.choose_spec (hsurj₁ a)
    have hdiff : ((1 : G₁), (Classical.choose (hsurj₁ a)).1.2⁻¹ * b) ∈ H := by
      have hprod := H.mul_mem (H.inv_mem hch) hab
      have heq : (Classical.choose (hsurj₁ a)).1⁻¹ * (a, b) =
          ((1 : G₁), (Classical.choose (hsurj₁ a)).1.2⁻¹ * b) := by
        ext
        · change (Classical.choose (hsurj₁ a)).1.1⁻¹ * a = 1
          rw [hfst, inv_mul_cancel]
        · rfl
      rwa [heq] at hprod
    exact QuotientGroup.eq.mpr hdiff
  let φHom : G₁ →* G₂ ⧸ N₂ :=
    { toFun := liftFun
      map_one' := hlift_spec 1 1 H.one_mem
      map_mul' := fun a₁ a₂ => by
        obtain ⟨⟨⟨_, b₁⟩, h₁⟩, rfl⟩ := hsurj₁ a₁
        obtain ⟨⟨⟨_, b₂⟩, h₂⟩, rfl⟩ := hsurj₁ a₂
        rw [hlift_spec _ _ h₁, hlift_spec _ _ h₂, hlift_spec _ _ (H.mul_mem h₁ h₂)]
        rfl }
  have hker : N₁ ≤ φHom.ker := fun a ha => by
    change liftFun a = 1
    exact hlift_spec a 1 ha
  let φ : G₁ ⧸ N₁ →* G₂ ⧸ N₂ := QuotientGroup.lift N₁ φHom hker
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      obtain ⟨⟨⟨a', b⟩, hab⟩, ha'⟩ := hsurj₁ a
      have ha_eq : a' = a := ha'
      subst ha_eq
      have hb : QuotientGroup.mk b = (QuotientGroup.mk 1 : G₂ ⧸ N₂) := by
        have : φ (QuotientGroup.mk a') = liftFun a' := rfl
        rw [this, hlift_spec a' b hab] at hq
        exact hq
      have hbN2 : b ∈ N₂ := by
        have h1 : b⁻¹ * 1 ∈ N₂ := QuotientGroup.eq.mp hb
        simpa using N₂.inv_mem h1
      have haN1 : a' ∈ N₁ := by
        have := H.mul_mem hab (H.inv_mem hbN2)
        simpa [N₁] using this
      exact (QuotientGroup.eq_one_iff a').mpr haN1
  have hφ_surj : Function.Surjective φ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨⟨⟨a, b'⟩, hab⟩, hb'⟩ := hsurj₂ b
      have hb_eq : b' = b := hb'
      subst hb_eq
      refine ⟨QuotientGroup.mk a, ?_⟩
      exact hlift_spec a b' hab
  have hN1_top : N₁ = ⊤ := hno N₁ N₂ ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩
  rw [eq_top_iff]
  intro ⟨a, b⟩ _
  obtain ⟨⟨⟨a', b'⟩, ha'b⟩, hb'⟩ := hsurj₂ b
  have hb_eq : b' = b := hb'
  subst hb_eq
  have haN1 : a * a'⁻¹ ∈ N₁ := by rw [hN1_top]; trivial
  have hprod := H.mul_mem haN1 ha'b
  simpa using hprod

theorem subdirect_prod_nonabelian_simple_eq_top :
    ∀ (k : ℕ) (G : Fin k → Type*) [∀ i, Group (G i)]
      (_hsimple : ∀ i, IsSimpleGroup (G i))
      (_hnonab : ∀ i, ¬ ∀ x y : G i, x * y = y * x)
      (H : Subgroup (∀ i, G i))
      (_hsurj : ∀ i, Function.Surjective (fun x : H => x.1 i))
      (_hnograph : ∀ (i j : Fin k), i ≠ j → ¬ ∃ φ : G i ≃* G j, ∀ x ∈ H, φ (x i) = x j),
      H = ⊤
  | 0, G, _, _, _, H, _, _ => by
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 := funext fun i => i.elim0
    rw [hx]
    exact H.one_mem
  | k + 1, G, _, hsimple, hnonab, H, hsurj, hnograph => by
    let proj : (∀ i : Fin (k + 1), G i) →* (∀ i : Fin k, G i.castSucc) :=
      { toFun := fun x i => x i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let H' : Subgroup (∀ i : Fin k, G i.castSucc) := H.map proj
    have hH'_top : H' = ⊤ := by
      apply subdirect_prod_nonabelian_simple_eq_top k (fun i => G i.castSucc)
        (fun i => hsimple i.castSucc) (fun i => hnonab i.castSucc) H'
      · intro i g
        obtain ⟨⟨x, hxH⟩, hxi⟩ := hsurj i.castSucc g
        exact ⟨⟨proj x, ⟨x, hxH, rfl⟩⟩, hxi⟩
      · intro i j hij ⟨φ, hφ⟩
        apply hnograph i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)
        exact ⟨φ, fun x hx => hφ (proj x) ⟨x, hx, rfl⟩⟩
    let embLast (g : G (Fin.last k)) : ∀ i : Fin (k + 1), G i := fun i =>
      if h : i = Fin.last k then h ▸ g else 1
    have hembLast_mul : ∀ a b : G (Fin.last k), embLast (a * b) = embLast a * embLast b := by
      intro a b; ext i; by_cases h : i = Fin.last k
      · subst h; simp [embLast]
      · simp [embLast, h]
    have hembLast_one : embLast 1 = 1 := by
      ext i; by_cases h : i = Fin.last k
      · subst h; simp [embLast]
      · simp [embLast, h]
    have hembLast_inv : ∀ a : G (Fin.last k), embLast a⁻¹ = (embLast a)⁻¹ := by
      intro a; ext i; by_cases h : i = Fin.last k
      · subst h; simp [embLast]
      · simp [embLast, h]
    let K : Subgroup (G (Fin.last k)) :=
      { carrier := {g | embLast g ∈ H}
        one_mem' := by change embLast 1 ∈ H; rw [hembLast_one]; exact H.one_mem
        mul_mem' := fun {a b} ha hb => by
          change embLast (a * b) ∈ H; rw [hembLast_mul]; exact H.mul_mem ha hb
        inv_mem' := fun {a} ha => by
          change embLast a⁻¹ ∈ H; rw [hembLast_inv]; exact H.inv_mem ha }
    have hK_norm : K.Normal := ⟨fun n hn g => by
      obtain ⟨⟨x, hxH⟩, hxl⟩ := hsurj (Fin.last k) g
      have hconj : x * embLast n * x⁻¹ ∈ H := H.mul_mem (H.mul_mem hxH hn) (H.inv_mem hxH)
      have hxl' : x (Fin.last k) = g := hxl
      have heq : x * embLast n * x⁻¹ = embLast (g * n * g⁻¹) := by
        ext i
        by_cases h : i = Fin.last k
        · subst h; simp [embLast, hxl']
        · simp [embLast, h]
      rw [heq] at hconj
      exact hconj⟩
    have : IsSimpleGroup (G (Fin.last k)) := hsimple (Fin.last k)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hKbot | hKtop
    · exfalso
      have huniq : ∀ x y : ∀ i : Fin (k + 1), G i, x ∈ H → y ∈ H → proj x = proj y →
          x (Fin.last k) = y (Fin.last k) := by
        intro x y hx hy hp
        have hmem : x * y⁻¹ ∈ H := H.mul_mem hx (H.inv_mem hy)
        have heq : x * y⁻¹ = embLast (x (Fin.last k) * (y (Fin.last k))⁻¹) := by
          ext i
          by_cases h : i = Fin.last k
          · subst h; simp [embLast]
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
            have hpj := congr_fun hp j
            simp [proj] at hpj
            simp [embLast, h, hpj]
        rw [heq] at hmem
        have hbot : x (Fin.last k) * (y (Fin.last k))⁻¹ = 1 := by
          have : x (Fin.last k) * (y (Fin.last k))⁻¹ ∈ K := hmem
          rw [hKbot] at this
          exact this
        exact mul_inv_eq_one.mp hbot
      have hexLift : ∀ u : ∀ i : Fin k, G i.castSucc, ∃ x ∈ H, proj x = u := by
        intro u
        have hu : u ∈ H' := by rw [hH'_top]; trivial
        exact hu
      let Φ : (∀ i : Fin k, G i.castSucc) →* G (Fin.last k) :=
        { toFun := fun u => (Classical.choose (hexLift u)) (Fin.last k)
          map_one' := by
            have h1 := Classical.choose_spec (hexLift 1)
            exact huniq _ 1 h1.1 H.one_mem (by simpa using h1.2)
          map_mul' := fun u v => by
            have hu := Classical.choose_spec (hexLift u)
            have hv := Classical.choose_spec (hexLift v)
            have huv := Classical.choose_spec (hexLift (u * v))
            have hmul_mem : Classical.choose (hexLift u) * Classical.choose (hexLift v) ∈ H :=
              H.mul_mem hu.1 hv.1
            have hmul_proj : proj (Classical.choose (hexLift u) * Classical.choose (hexLift v)) =
                u * v := by rw [map_mul, hu.2, hv.2]
            exact huniq _ _ huv.1 hmul_mem (huv.2.trans hmul_proj.symm) }
      have hΦ_eq : ∀ x ∈ H, Φ (proj x) = x (Fin.last k) := by
        intro x hx
        have hspec := Classical.choose_spec (hexLift (proj x))
        exact huniq _ x hspec.1 hx hspec.2
      have hΦ_surj : Function.Surjective Φ := by
        intro g
        obtain ⟨⟨x, hx⟩, hxl⟩ := hsurj (Fin.last k) g
        exact ⟨proj x, (hΦ_eq x hx).trans hxl⟩
      let inj (i : Fin k) : G i.castSucc →* (∀ j : Fin k, G j.castSucc) :=
        { toFun := fun a j => if h : j = i then h ▸ a else 1
          map_one' := by
            ext j; by_cases h : j = i
            · subst h; simp
            · simp [h]
          map_mul' := fun a b => by
            ext j; by_cases h : j = i
            · subst h; simp
            · simp [h] }
      let Φi (i : Fin k) : G i.castSucc →* G (Fin.last k) := Φ.comp (inj i)
      have hinj_comm : ∀ (i j : Fin k), i ≠ j → ∀ (a : G i.castSucc) (b : G j.castSucc),
          inj i a * inj j b = inj j b * inj i a := by
        intro i j hij a b; ext t
        by_cases h1 : t = i
        · subst h1; simp [inj, hij]
        · by_cases h2 : t = j
          · subst h2; simp [inj, h1]
          · simp [inj, h1, h2]
      have hrange_norm : ∀ i : Fin k, (Φi i).range.Normal := fun i =>
        ⟨fun n hn g => by
          rcases hn with ⟨a, rfl⟩
          obtain ⟨u, rfl⟩ := hΦ_surj g
          refine ⟨u i * a * (u i)⁻¹, ?_⟩
          have heq : u * inj i a * u⁻¹ = inj i (u i * a * (u i)⁻¹) := by
            ext j
            by_cases h : j = i
            · subst h; simp [inj]
            · simp [inj, h]
          change Φ (inj i (u i * a * (u i)⁻¹)) = Φ u * Φ (inj i a) * (Φ u)⁻¹
          rw [← heq, map_mul, map_mul, map_inv]⟩
      have hex_i0 : ∃ i₀ : Fin k, (Φi i₀).range = ⊤ := by
        by_contra hnone
        push Not at hnone
        have hall_bot : ∀ i : Fin k, (Φi i).range = ⊥ := fun i => by
          have := hrange_norm i
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Φi i).range with hb | ht
          · exact hb
          · exact absurd ht (hnone i)
        have hall_one : ∀ (i : Fin k) (a : G i.castSucc), Φi i a = 1 := fun i a => by
          have : Φi i a ∈ (Φi i).range := ⟨a, rfl⟩
          rw [hall_bot i] at this
          exact this
        have hdecomp : ∀ (s : Finset (Fin k)) (u : ∀ i : Fin k, G i.castSucc),
            (∀ i ∉ s, u i = 1) → Φ u = 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro u hu
            have hu1 : u = 1 := funext fun i => hu i (Finset.notMem_empty i)
            rw [hu1, map_one]
          | @insert a s ha ih =>
            intro u hu
            let u' : ∀ i : Fin k, G i.castSucc := fun i => if i = a then 1 else u i
            have hu_eq : u = inj a (u a) * u' := by
              ext j; by_cases h : j = a
              · subst h; simp [inj, u']
              · simp [inj, u', h]
            rw [hu_eq, map_mul]
            have h1 : Φ (inj a (u a)) = 1 := hall_one a (u a)
            have h2 : Φ u' = 1 := ih u' fun i hi => by
              by_cases h : i = a
              · simp [u', h]
              · simp [u', h]; exact hu i (by simp [h, hi])
            rw [h1, h2, mul_one]
        apply hnonab (Fin.last k)
        intro x y
        obtain ⟨ux, rfl⟩ := hΦ_surj x
        obtain ⟨uy, rfl⟩ := hΦ_surj y
        rw [hdecomp Finset.univ ux (fun _ h => absurd (Finset.mem_univ _) h),
            hdecomp Finset.univ uy (fun _ h => absurd (Finset.mem_univ _) h)]
      obtain ⟨i₀, hi0_top⟩ := hex_i0
      have hother_one : ∀ (j : Fin k), j ≠ i₀ → ∀ a : G j.castSucc, Φi j a = 1 := by
        intro j hji a
        have hcent : ∀ y : G (Fin.last k), Φi j a * y = y * Φi j a := by
          intro y
          have hy : y ∈ (Φi i₀).range := by rw [hi0_top]; trivial
          rcases hy with ⟨b, rfl⟩
          change Φ (inj j a) * Φ (inj i₀ b) = Φ (inj i₀ b) * Φ (inj j a)
          rw [← map_mul, ← map_mul, hinj_comm j i₀ hji]
        let Z := Subgroup.center (G (Fin.last k))
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Z with hZbot | hZtop
        · have : Φi j a ∈ Z := Subgroup.mem_center_iff.mpr (fun g => (hcent g).symm)
          rw [hZbot] at this
          exact this
        · exfalso
          apply hnonab (Fin.last k)
          intro x y
          have hx : x ∈ Z := by rw [hZtop]; trivial
          exact (Subgroup.mem_center_iff.mp hx y).symm
      have hΦ_eq_i0 : ∀ u : ∀ i : Fin k, G i.castSucc, Φ u = Φi i₀ (u i₀) := by
        intro u
        let u' : ∀ i : Fin k, G i.castSucc := fun i => if i = i₀ then 1 else u i
        have hu_eq : u = inj i₀ (u i₀) * u' := by
          ext j; by_cases h : j = i₀
          · subst h; simp [inj, u']
          · simp [inj, u', h]
        rw [hu_eq, map_mul]
        have hu'_one : ∀ (s : Finset (Fin k)) (v : ∀ i : Fin k, G i.castSucc),
            v i₀ = 1 → (∀ i ∉ s, v i = 1) → Φ v = 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro v _ hv
            have hv1 : v = 1 := funext fun i => hv i (Finset.notMem_empty i)
            rw [hv1, map_one]
          | @insert a s ha ih =>
            intro v hvi0 hv
            let v' : ∀ i : Fin k, G i.castSucc := fun i => if i = a then 1 else v i
            have hv_eq : v = inj a (v a) * v' := by
              ext j; by_cases h : j = a
              · subst h; simp [inj, v']
              · simp [inj, v', h]
            rw [hv_eq, map_mul]
            have h1 : Φ (inj a (v a)) = 1 := by
              by_cases h : a = i₀
              · subst h; rw [hvi0, map_one, map_one]
              · exact hother_one a h (v a)
            have h2 : Φ v' = 1 := ih v' (by by_cases h : i₀ = a <;> simp [v', h, hvi0]) fun i hi => by
              by_cases h : i = a
              · simp [v', h]
              · simp [v', h]; exact hv i (by simp [h, hi])
            rw [h1, h2, mul_one]
        rw [hu'_one Finset.univ u' (by simp [u']) (fun _ h => absurd (Finset.mem_univ _) h), mul_one]
        rw [← hu_eq]
        rfl
      have hΦi0_inj : Function.Injective (Φi i₀) := by
        rw [injective_iff_map_eq_one]
        have : IsSimpleGroup (G i₀.castSucc) := hsimple i₀.castSucc
        have : (Φi i₀).ker.Normal := MonoidHom.normal_ker _
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Φi i₀).ker with hkb | hkt
        · intro a ha
          have : a ∈ (Φi i₀).ker := ha
          rw [hkb] at this
          exact this
        · exfalso
          apply hnonab (Fin.last k)
          intro x y
          have hx : x ∈ (Φi i₀).range := by rw [hi0_top]; trivial
          have hy : y ∈ (Φi i₀).range := by rw [hi0_top]; trivial
          rcases hx with ⟨ax, rfl⟩
          rcases hy with ⟨ay, rfl⟩
          have hax : ax ∈ (Φi i₀).ker := by rw [hkt]; trivial
          have hay : ay ∈ (Φi i₀).ker := by rw [hkt]; trivial
          rw [MonoidHom.mem_ker.mp hax, MonoidHom.mem_ker.mp hay]
      have hΦi0_surj : Function.Surjective (Φi i₀) := fun y => by
        have : y ∈ (Φi i₀).range := by rw [hi0_top]; trivial
        exact this
      apply hnograph i₀.castSucc (Fin.last k) (Fin.castSucc_lt_last i₀).ne
      refine ⟨MulEquiv.ofBijective (Φi i₀) ⟨hΦi0_inj, hΦi0_surj⟩, fun x hx => ?_⟩
      change Φi i₀ (x i₀.castSucc) = x (Fin.last k)
      have hpx : proj x i₀ = x i₀.castSucc := rfl
      rw [← hpx, ← hΦ_eq_i0 (proj x), hΦ_eq x hx]
    · rw [eq_top_iff]
      intro x _
      have hu : proj x ∈ H' := by rw [hH'_top]; trivial
      rcases hu with ⟨y, hyH, hy_proj⟩
      have hdiff_mem : x (Fin.last k) * (y (Fin.last k))⁻¹ ∈ K := by rw [hKtop]; trivial
      have hx_eq : x = embLast (x (Fin.last k) * (y (Fin.last k))⁻¹) * y := by
        ext i
        by_cases h : i = Fin.last k
        · subst h; simp [embLast]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
          have hpj := congr_fun hy_proj j
          simp [proj] at hpj
          simp [embLast, h, hpj]
      rw [hx_eq]
      exact H.mul_mem hdiff_mem hyH

end

/-! ### 3. Section 13.2 (Lemma 13.1): Invertibility of `b_i ↦ b_i - ∑_j b_j` -/

def a3EigenMatrix (k : Type*) [CommRing k] : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j => if i = j then (0 : k) else -1

theorem a3EigenMatrix_mulVec {k : Type*} [CommRing k] (b : Fin 3 → k) (i : Fin 3) :
    (a3EigenMatrix k).mulVec b i = b i - ∑ j : Fin 3, b j := by
  fin_cases i <;> simp [a3EigenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem a3EigenMatrix_det {k : Type*} [CommRing k] :
    (a3EigenMatrix k).det = -2 := by
  rw [Matrix.det_fin_three]
  simp [a3EigenMatrix]
  ring

theorem a3EigenMatrix_isUnit_det {k : Type*} [Field k] [CharZero k] :
    IsUnit (a3EigenMatrix k).det := by
  rw [a3EigenMatrix_det]
  exact (show (-2 : k) ≠ 0 by norm_num).isUnit

/-- Standard `6 × 6` alternating symplectic form `J_6 = [[0, I_3], [-I_3, 0]]` on `L ⊕ L^∨`
(Lemma 13.1, split `C_3`). -/
def sp6Form (k : Type*) [CommRing k] : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of fun i j =>
    if i.val + 3 = j.val then (1 : k)
    else if j.val + 3 = i.val then -1
    else 0

/-- Diagonal Lie algebra element `diag(b_0, b_1, b_2, -b_0, -b_1, -b_2) ∈ sp_6(k)` acting as
multiplication by `b` on `L` and `-b^T` on `L^∨` (Lemma 13.1, split `C_3`). -/
def sp6DiagLie {k : Type*} [CommRing k] (b : Fin 3 → k) : Matrix (Fin 6) (Fin 6) k :=
  Matrix.diagonal fun i : Fin 6 =>
    if h : i.val < 3 then b ⟨i.val, h⟩ else -b ⟨i.val - 3, by omega⟩

/-- Lemma 13.1 (Case 1, split `Sp_6`): `J_6` is skew-symmetric, `sp6DiagLie b` belongs to the
symplectic Lie algebra (`X^T J_6 + J_6 X = 0`), and its square has the 3 repeated eigenvalue
squares `b_0^2, b_1^2, b_2^2`. -/
theorem lemma_13_1_split_sp6 {k : Type*} [CommRing k] (b : Fin 3 → k) :
    (sp6Form k).transpose = -(sp6Form k) ∧
    (sp6DiagLie b).transpose * sp6Form k + sp6Form k * sp6DiagLie b = 0 ∧
    sp6DiagLie b * sp6DiagLie b =
      Matrix.diagonal (fun i : Fin 6 => (b ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sp6Form]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sp6Form, sp6DiagLie, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_six]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sp6DiagLie, Matrix.mul_apply, Matrix.diagonal, sq]

/-- Split model of the skew-adjoint quaternion-hermitian Lie element `J b` on `L ⊗_k D`
(`J` pure quaternion with `J^2 = c ∈ kˣ`, Lemma 13.1, nonsplit `C_3`): three `2 × 2` blocks
`b_i • [[0, 1], [c, 0]]`. -/
def quatC3Lie {k : Type*} [CommRing k] (c : k) (b : Fin 3 → k) : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      let bi := b ⟨i.val / 2, by omega⟩
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then bi
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then c * bi
      else 0
    else 0

/-- Coordinate matrix identity supporting Lemma 13.1 (Case 2, quaternion hermitian `C_3`):
the split block matrix `quatC3Lie c b` is traceless and its square is diagonal with entries
`c * b_i^2` (`i = 0, 1, 2`). -/
theorem lemma_13_1_quat_c3 {k : Type*} [CommRing k] (c : k) (b : Fin 3 → k) :
    (quatC3Lie c b).trace = 0 ∧
    quatC3Lie c b * quatC3Lie c b =
      Matrix.diagonal (fun i : Fin 6 => c * (b ⟨i.val / 2, by omega⟩) ^ 2) := by
  constructor
  · simp [quatC3Lie, Matrix.trace, Fin.sum_univ_six]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatC3Lie, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_six, sq] <;> ring

/-- Traceless `4 × 4` diagonal Lie element `diag(b_0, b_1, b_2, -(b_0 + b_1 + b_2)) ∈ sl_4(k)`
acting on `L ⊕ k` (Lemma 13.1, split inner `A_3`). -/
def a3DiagLie {k : Type*} [CommRing k] (b : Fin 3 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.diagonal ![b 0, b 1, b 2, -(b 0 + b 1 + b 2)]

/-- The six unordered basis pairs `{(0,3), (1,3), (2,3), (1,2), (0,2), (0,1)}` of `∧²(k^4)`
paired into three opposite pairs `{i, i+3}` (`i ∈ Fin 3`). -/
def wedge2Pair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 3)
  | 1 => (1, 3)
  | 2 => (2, 3)
  | 3 => (1, 2)
  | 4 => (0, 2)
  | 5 => (0, 1)

/-- Coordinate matrix eigenvalue-sum identities supporting Lemma 13.1 (Cases 3 & 4, split inner
`A_3` and outer `A_3`):
1. `a3DiagLie b` is traceless;
2. Its six pairwise diagonal sums `e_p + e_q` at `wedge2Pair idx` equal
   `± (a3EigenMatrix k).mulVec b i`;
3. Multiplying squares by any scalar `c : k` scales all six squares uniformly by `c`. -/
theorem lemma_13_1_split_and_outer_a3 {k : Type*} [CommRing k] (b : Fin 3 → k) (c : k) :
    (a3DiagLie b).trace = 0 ∧
    (∀ i : Fin 3,
      let p := wedge2Pair ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
      let q := wedge2Pair ⟨i.val + 3, Nat.add_lt_add_right i.isLt 3⟩
      let e := fun r : Fin 4 => (a3DiagLie b) r r
      e p.1 + e p.2 = (a3EigenMatrix k).mulVec b i ∧
      e q.1 + e q.2 = -((a3EigenMatrix k).mulVec b i) ∧
      c * (e p.1 + e p.2) ^ 2 = c * ((a3EigenMatrix k).mulVec b i) ^ 2 ∧
      c * (e q.1 + e q.2) ^ 2 = c * ((a3EigenMatrix k).mulVec b i) ^ 2) := by
  constructor
  · simp [a3DiagLie, Matrix.trace, Matrix.diagonal, Fin.sum_univ_four]
  · intro i
    fin_cases i <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [wedge2Pair, a3DiagLie, a3EigenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      try ring

/-! ### 4. Section 13.3: Inner Orthogonal Forms — `S_4` Obstruction and `V_4`/`C_4` Pair Actions -/

def pairPartner0 (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
  let a := σ 0; let b := σ 1
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

def pairPartner1 (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
  let a := σ 0; let b := σ 2
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

def pairPartner2 (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
  let a := σ 0; let b := σ 3
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

def s4OnPairsFun (σ : Equiv.Perm (Fin 4)) : Fin 3 → Fin 3
  | 0 => pairPartner0 σ
  | 1 => pairPartner1 σ
  | 2 => pairPartner2 σ

theorem s4OnPairsFun_mul (σ τ : Equiv.Perm (Fin 4)) (x : Fin 3) :
    s4OnPairsFun (σ * τ) x = s4OnPairsFun σ (s4OnPairsFun τ x) := by
  revert σ τ x
  decide

theorem s4OnPairsFun_one (x : Fin 3) : s4OnPairsFun 1 x = x := by
  revert x
  decide

/-- The canonical homomorphism `S_4 →* S_3` via the 3 complementary-pair partitions of `Fin 4`. -/
def s4ToS3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := s4OnPairsFun σ
      invFun := s4OnPairsFun σ⁻¹
      left_inv := fun x => by rw [← s4OnPairsFun_mul, inv_mul_cancel, s4OnPairsFun_one]
      right_inv := fun x => by rw [← s4OnPairsFun_mul, mul_inv_cancel, s4OnPairsFun_one] }
  map_one' := Equiv.ext fun x => s4OnPairsFun_one x
  map_mul' σ τ := Equiv.ext fun x => s4OnPairsFun_mul σ τ x

theorem klein4_trivial_on_pairs :
    ∀ σ : Equiv.Perm (Fin 4), σ ∈ s4ToS3.ker ↔
      σ = 1 ∨ σ = (Equiv.swap 0 1) * (Equiv.swap 2 3) ∨
      σ = (Equiv.swap 0 2) * (Equiv.swap 1 3) ∨
      σ = (Equiv.swap 0 3) * (Equiv.swap 1 2) := by
  decide

theorem cycle4_acts_as_transposition_on_pairs (σ : Equiv.Perm (Fin 4))
    (h4 : orderOf σ = 4) :
    orderOf (s4ToS3 σ) = 2 := by
  rw [orderOf_eq_two_iff_isOrd2]
  have h4' : isOrd4 σ := (orderOf_eq_four_iff_isOrd4 σ).mp h4
  have hdec : ∀ τ : Equiv.Perm (Fin 4), isOrd4 τ → isOrd2 (s4ToS3 τ) := by decide
  exact hdec σ h4'

/-! Computable finite-check lemmas on `S_4` (outside `classical` scope so `decide` stays pure!) -/

theorem s4_three_cycle_of_s4ToS3 (g : Equiv.Perm (Fin 4)) (h : isOrd3 (s4ToS3 g)) :
    isOrd3 g := by revert g h; decide

theorem s4_a4_order_cases (y : Equiv.Perm (Fin 4)) (hy : Equiv.Perm.sign y = 1) :
    y = 1 ∨ isOrd2 y ∨ isOrd3 y := by revert y hy; decide

theorem s4_a4_non_three_cycle_card :
    (Finset.univ.filter (fun x : Equiv.Perm (Fin 4) =>
      Equiv.Perm.sign x = 1 ∧ ¬ isOrd3 x)).card = 4 := by decide

theorem s4_a4_card :
    (Finset.univ.filter (fun x : Equiv.Perm (Fin 4) => Equiv.Perm.sign x = 1)).card = 12 := by
  decide

theorem s4_two_ord3_gen7 (x y : Equiv.Perm (Fin 4))
    (hx : isOrd3 x) (hy : isOrd3 y) (h1 : y ≠ x) (h2 : y ≠ x * x) :
    (Finset.univ.filter fun z => z = 1 ∨ z = x ∨ z = x * x ∨ z = y ∨ z = y * y ∨
      z = x * y ∨ z = y * x).card = 7 := by
  revert x y hx hy h1 h2; decide

theorem s4_ord2_ord3_gen7 (a b : Equiv.Perm (Fin 4))
    (haA : Equiv.Perm.sign a = 1) (ha : isOrd2 a) (hb : isOrd3 b) :
    (Finset.univ.filter fun z => z = 1 ∨ z = a ∨ z = b ∨ z = b * b ∨
      z = a * b ∨ z = b * a ∨ z = b * a * (b * b)).card = 7 := by
  revert a b haA ha hb; decide

theorem s4_odd_order_elem_is_ord3 (y : Equiv.Perm (Fin 4))
    (h1 : y ≠ 1) (h2 : ¬ isOrd2 y) (h4 : ¬ isOrd4 y) : isOrd3 y := by
  revert y h1 h2 h4; decide

/-- Explicit list of all 8 three-cycles in `S_4` (so conjugation checks run in milliseconds). -/
theorem s4_isOrd3_cases (y : Equiv.Perm (Fin 4)) (hy : isOrd3 y) :
    y = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ y = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
    y = Equiv.swap 0 1 * Equiv.swap 1 3 ∨ y = Equiv.swap 1 3 * Equiv.swap 0 1 ∨
    y = Equiv.swap 0 2 * Equiv.swap 2 3 ∨ y = Equiv.swap 2 3 * Equiv.swap 0 2 ∨
    y = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ y = Equiv.swap 2 3 * Equiv.swap 1 2 := by
  revert y hy; decide

/-- For every 3-cycle `y ∈ S_4`, some involution `v ∈ V_4 ≤ A_4` satisfies
`isOrd2 (y * (v * (y * y) * v))` (i.e. `[y, v] = y * (v * y⁻¹ * v⁻¹) ∈ V_4 \ {1}` has order 2!). -/
theorem s4_ord3_has_v4_conj_ord2 (y : Equiv.Perm (Fin 4)) (hy : isOrd3 y) :
    let v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    isOrd2 (y * (v1 * (y * y) * v1)) ∨ isOrd2 (y * (v2 * (y * y) * v2)) ∨
      isOrd2 (y * (v3 * (y * y) * v3)) := by
  rcases s4_isOrd3_cases y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For every nontrivial `y ∈ S_4`, one of two fixed 3-cycles `c1 = (0 1 2)`, `c2 = (1 2 3)` in
`A_4` conjugates `y` to an element that either does not commute with `y`, or is a distinct
involution! -/
theorem s4_nontrivial_has_a4_obstruction (y : Equiv.Perm (Fin 4)) (hy : y ≠ 1) :
    let c1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c2 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    (y * (c1 * y * (c1 * c1)) ≠ (c1 * y * (c1 * c1)) * y ∨
      (isOrd2 y ∧ isOrd2 (c1 * y * (c1 * c1)) ∧ c1 * y * (c1 * c1) ≠ y)) ∨
    (y * (c2 * y * (c2 * c2)) ≠ (c2 * y * (c2 * c2)) * y ∨
      (isOrd2 y ∧ isOrd2 (c2 * y * (c2 * c2)) ∧ c2 * y * (c2 * c2) ≠ y)) := by
  revert y hy; decide

/-- In any finite cyclic group (generated by `gen`), there is at most one element of order 2! -/
theorem cyclic_unique_involution {G : Type*} [Group G] [Finite G] (gen : G)
    (i j : ℕ) (hi : orderOf (gen ^ i) = 2) (hj : orderOf (gen ^ j) = 2) :
    gen ^ i = gen ^ j := by
  have hfin : IsOfFinOrder gen := isOfFinOrder_of_finite gen
  have hpos : 0 < orderOf gen := orderOf_pos_iff.mpr hfin
  have hdvd : ∀ k : ℕ, orderOf (gen ^ k) = 2 →
      orderOf gen / Nat.gcd (orderOf gen) k = 2 := by
    intro k hk
    rw [orderOf_pow] at hk
    exact hk
  have hg1 := hdvd i hi
  have hg2 := hdvd j hj
  have hdiv_mul : ∀ k : ℕ, orderOf gen / Nat.gcd (orderOf gen) k = 2 →
      orderOf gen = 2 * Nat.gcd (orderOf gen) k := by
    intro k hk
    have hd : Nat.gcd (orderOf gen) k ∣ orderOf gen := Nat.gcd_dvd_left _ _
    have hmul := Nat.div_mul_cancel hd
    rw [hk] at hmul
    omega
  have hn1 := hdiv_mul i hg1
  have hn2 := hdiv_mul j hg2
  set m := Nat.gcd (orderOf gen) i
  have hm_eq : Nat.gcd (orderOf gen) j = m := by omega
  have hmi : m ∣ i := Nat.gcd_dvd_right _ _
  have hmj : m ∣ j := hm_eq ▸ Nat.gcd_dvd_right _ _
  rcases hmi with ⟨qi, hqi⟩
  rcases hmj with ⟨qj, hqj⟩
  have hodd : ∀ q : ℕ, orderOf (gen ^ (m * q)) = 2 → q % 2 = 1 := by
    intro q hq
    by_contra hnot
    have heven : q % 2 = 0 := by omega
    have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero heven
    rcases h2dvd with ⟨t, rfl⟩
    have hpow1 : gen ^ (m * (2 * t)) = 1 := by
      have : m * (2 * t) = orderOf gen * t := by rw [hn1]; ring
      rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [hpow1, orderOf_one] at hq
    omega
  have hqi_odd := hodd qi (hqi ▸ hi)
  have hqj_odd := hodd qj (hqj ▸ hj)
  have hmod : ∀ q : ℕ, q % 2 = 1 → gen ^ (m * q) = gen ^ m := by
    intro q hq
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    have hexp : m * q = orderOf gen * (q / 2) + m := by
      calc m * q = m * (2 * (q / 2) + 1) := by conv_lhs => rw [hq_eq]
        _ = (2 * m) * (q / 2) + m := by ring
        _ = orderOf gen * (q / 2) + m := by rw [← hn1]
    rw [hexp, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  rw [hqi, hqj, hmod qi hqi_odd, hmod qj hqj_odd]

noncomputable section

/-- Section 13.3, key finite-group lemma for odd residue characteristic:
any transitive subgroup `G ≤ S_4` containing an element `σ` with `orderOf (s4ToS3 σ) = 3`
has NO nontrivial normal subgroup of odd order, NO nontrivial cyclic normal subgroup, and is
NOT cyclic! -/
theorem s4_transitive_with_three_cycle_properties (G : Subgroup (Equiv.Perm (Fin 4)))
    (htrans : ∀ a b : Fin 4, ∃ g ∈ G, g a = b)
    (h3 : ∃ g ∈ G, orderOf (s4ToS3 g) = 3) :
    (alternatingGroup (Fin 4) ≤ G) ∧
    (∀ N : Subgroup (Equiv.Perm (Fin 4)), N ≤ G →
      (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → Odd (Nat.card N) → N = ⊥) ∧
    (∀ N : Subgroup (Equiv.Perm (Fin 4)), N ≤ G →
      (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) →
      (∃ x ∈ N, ∀ y ∈ N, ∃ k : ℕ, x ^ k = y) → N = ⊥) ∧
    (¬ ∃ x ∈ G, ∀ y ∈ G, ∃ k : ℕ, x ^ k = y) := by
  classical
  obtain ⟨g0, hg0G, hg0_ord⟩ := h3
  have hord3 : orderOf g0 = 3 :=
    (orderOf_eq_three_iff_isOrd3 g0).mpr
      (s4_three_cycle_of_s4ToS3 g0 ((orderOf_eq_three_iff_isOrd3 _).mp hg0_ord))
  have hA4_le : alternatingGroup (Fin 4) ≤ G := by
    have hcard_S4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    let _ : Fintype G := Fintype.ofFinite G
    have h3_dvd : 3 ∣ Fintype.card G := by
      have h1 : orderOf (⟨g0, hg0G⟩ : G) ∣ Fintype.card G := orderOf_dvd_card
      have h2 : orderOf (⟨g0, hg0G⟩ : G) = orderOf g0 := (Subgroup.orderOf_coe (⟨g0, hg0G⟩ : G)).symm
      rwa [h2, hord3] at h1
    have h4_dvd : 4 ∣ Fintype.card G := by
      let stab := MulAction.stabilizer G (0 : Fin 4)
      have hmul := Subgroup.card_mul_index stab
      have horb_eq : MulAction.orbit G (0 : Fin 4) = Set.univ := by
        ext x
        simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
        obtain ⟨g, hg, hgx⟩ := htrans 0 x
        exact ⟨⟨g, hg⟩, hgx⟩
      have hidx : stab.index = 4 := by
        have e := MulAction.orbitEquivQuotientStabilizer G (0 : Fin 4)
        rw [Subgroup.index, Nat.card_congr e.symm, horb_eq, Nat.card_coe_set_eq]
        simp
      rw [hidx] at hmul
      rw [← Nat.card_eq_fintype_card]
      exact ⟨Nat.card stab, by omega⟩
    have h12_dvd : 12 ∣ Fintype.card G :=
      (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3_dvd h4_dvd
    have hle24 : Fintype.card G ≤ 24 := by
      calc Fintype.card G ≤ Fintype.card (Equiv.Perm (Fin 4)) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 24 := hcard_S4
    have hcard_cases : Fintype.card G = 12 ∨ Fintype.card G = 24 := by
      rcases h12_dvd with ⟨k, hk⟩
      have hk_pos : 0 < k := by have : 0 < Fintype.card G := Fintype.card_pos; omega
      have hk_le : k ≤ 2 := by omega
      interval_cases k <;> simp [hk]
    rcases hcard_cases with h12 | h24
    · intro σ hσ
      by_contra hnot
      have hG_not_le : ¬ (G ≤ alternatingGroup (Fin 4)) := by
        intro hle
        have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card (alternatingGroup (Fin 4)) =
              (Finset.univ.filter (fun x : Equiv.Perm (Fin 4) => Equiv.Perm.sign x = 1)).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.mem_alternatingGroup.mp x.2⟩⟩
                invFun := fun y => ⟨y.1, Equiv.Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp y.2).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [this, s4_a4_card]
        have heqG : G = alternatingGroup (Fin 4) := by
          apply Subgroup.eq_of_le_of_card_ge hle
          rw [hcardA4, Nat.card_eq_fintype_card, h12]
        exact hnot (heqG ▸ hσ)
      have hno6 : ∀ H : Subgroup (Equiv.Perm (Fin 4)), H ≤ alternatingGroup (Fin 4) →
          (Finset.univ.filter (· ∈ H)).card ≠ 6 := by
        intro H hH hcard6
        have hex2 : ∃ a ∈ H, isOrd2 a := by
          by_contra hno; push Not at hno
          have hord13 : ∀ x ∈ H, x = 1 ∨ isOrd3 x := fun x hx => by
            rcases s4_a4_order_cases x (Equiv.Perm.mem_alternatingGroup.mp (hH hx)) with rfl | h2 | h3
            · exact Or.inl rfl
            · exact absurd h2 (hno x hx)
            · exact Or.inr h3
          have hle3 : (Finset.univ.filter (· ∈ H)).card ≤ 3 := by
            by_cases hx : ∃ x ∈ H, isOrd3 x
            · rcases hx with ⟨x, hxH, hx3⟩
              have hsub : Finset.univ.filter (· ∈ H) ⊆ {1, x, x * x} := by
                intro y hy
                have hyH : y ∈ H := (Finset.mem_filter.mp hy).2
                rcases hord13 y hyH with rfl | hy3
                · simp
                · by_contra hnot3
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
                  have h7 := s4_two_ord3_gen7 x y hx3 hy3 hnot3.2.1 hnot3.2.2
                  have hsub7 : (Finset.univ.filter fun z => z = 1 ∨ z = x ∨ z = x * x ∨ z = y ∨ z = y * y ∨
                      z = x * y ∨ z = y * x) ⊆ Finset.univ.filter (· ∈ H) := by
                    intro z hz
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact H.one_mem
                    · exact hxH
                    · exact H.mul_mem hxH hxH
                    · exact hyH
                    · exact H.mul_mem hyH hyH
                    · exact H.mul_mem hxH hyH
                    · exact H.mul_mem hyH hxH
                  have := Finset.card_le_card hsub7
                  omega
              exact (Finset.card_le_card hsub).trans
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp))))
            · push Not at hx
              have hsub : Finset.univ.filter (· ∈ H) ⊆ {1} := by
                intro y hy
                have hyH : y ∈ H := (Finset.mem_filter.mp hy).2
                rcases hord13 y hyH with rfl | hy3
                · simp
                · exact absurd hy3 (hx y hyH)
              exact (Finset.card_le_card hsub).trans (by simp)
          omega
        have hex3 : ∃ b ∈ H, isOrd3 b := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.filter (· ∈ H) ⊆
              Finset.univ.filter (fun x : Equiv.Perm (Fin 4) =>
                Equiv.Perm.sign x = 1 ∧ ¬ isOrd3 x) := by
            intro x hx
            have hxH := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Equiv.Perm.mem_alternatingGroup.mp (hH hxH), hno x hxH⟩
          have := Finset.card_le_card hsub
          rw [s4_a4_non_three_cycle_card] at this
          omega
        rcases hex2 with ⟨a, haH, ha2⟩
        rcases hex3 with ⟨b, hbH, hb3⟩
        have hsub7 : (Finset.univ.filter fun z => z = 1 ∨ z = a ∨ z = b ∨ z = b * b ∨
            z = a * b ∨ z = b * a ∨ z = b * a * (b * b)) ⊆ Finset.univ.filter (· ∈ H) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact H.one_mem
          · exact haH
          · exact hbH
          · exact H.mul_mem hbH hbH
          · exact H.mul_mem haH hbH
          · exact H.mul_mem hbH haH
          · exact H.mul_mem (H.mul_mem hbH haH) (H.mul_mem hbH hbH)
        have := Finset.card_le_card hsub7
        rw [s4_ord2_ord3_gen7 a b (Equiv.Perm.mem_alternatingGroup.mp (hH haH)) ha2 hb3] at this
        omega
      let sgnG : G →* ℤˣ := Equiv.Perm.sign.comp G.subtype
      have hker_eq : ∀ g : G, g ∈ sgnG.ker ↔ g.1 ∈ alternatingGroup (Fin 4) := fun _ => Iff.rfl
      have hne_top : sgnG.ker ≠ ⊤ := by
        intro htop
        apply hG_not_le
        intro x hx
        have : (⟨x, hx⟩ : G) ∈ sgnG.ker := by rw [htop]; trivial
        exact (hker_eq ⟨x, hx⟩).mp this
      have hsurj : Function.Surjective sgnG := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one sgnG⟩
        · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ sgnG.ker := by
            by_contra hall; push Not at hall
            exact hne_top (eq_top_iff.mpr fun x _ => hall x)
          refine ⟨g, ?_⟩
          rcases Int.units_eq_one_or (sgnG g) with h1 | hm1
          · exact absurd h1 hg
          · exact hm1
      have hcard_ker : Nat.card sgnG.ker * 2 = 12 := by
        have h1 := Subgroup.card_mul_index sgnG.ker
        have hidx : sgnG.ker.index = 2 := by
          have heq := QuotientGroup.quotientKerEquivOfSurjective sgnG hsurj
          rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
          decide
        have hG12 : Nat.card G = 12 := by rw [Nat.card_eq_fintype_card, h12]
        rw [hidx, hG12] at h1
        exact h1
      have hcard6 : (Finset.univ.filter (· ∈ (G ⊓ alternatingGroup (Fin 4)))).card = 6 := by
        let S := Finset.univ.filter (· ∈ (G ⊓ alternatingGroup (Fin 4)))
        have hbi : Nat.card sgnG.ker = Nat.card S := by
          refine Nat.card_congr
            { toFun := fun x =>
                ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, (hker_eq x.1).mp x.2⟩⟩
              invFun := fun y =>
                ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩,
                  (hker_eq ⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩).mpr (Finset.mem_filter.mp y.2).2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hS : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        change S.card = 6
        omega
      exact hno6 (G ⊓ alternatingGroup (Fin 4)) inf_le_right hcard6
    · have htop : G = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_eq_fintype_card, h24, Nat.card_eq_fintype_card, hcard_S4]
      rw [htop]
      exact le_top
  refine ⟨hA4_le, ?_, ?_, ?_⟩
  · intro N hNG hNnorm hNodd
    by_contra hne
    obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun y hy => hall y hy)
    have hx_ord_odd : Odd (orderOf x) := by
      have hdvd : orderOf x ∣ Nat.card N := by
        have h1 : orderOf (⟨x, hxN⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
        have h2 : orderOf (⟨x, hxN⟩ : N) = orderOf x := (Subgroup.orderOf_coe (⟨x, hxN⟩ : N)).symm
        rwa [h2] at h1
      exact hNodd.of_dvd_nat hdvd
    have hx3 : isOrd3 x := by
      have hnot2 : ¬ isOrd2 x := fun h2 => by
        rw [(orderOf_eq_two_iff_isOrd2 x).mpr h2] at hx_ord_odd
        exact absurd hx_ord_odd (by decide)
      have hnot4 : ¬ isOrd4 x := fun h4 => by
        rw [(orderOf_eq_four_iff_isOrd4 x).mpr h4] at hx_ord_odd
        exact absurd hx_ord_odd (by decide)
      exact s4_odd_order_elem_is_ord3 x hx1 hnot2 hnot4
    have hxinv : x⁻¹ = x * x := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hx3.2)
    have hv_step : ∀ v : Equiv.Perm (Fin 4), Equiv.Perm.sign v = 1 → isOrd2 v →
        isOrd2 (x * (v * (x * x) * v)) → False := by
      intro v hvA hv2 hord2
      have hvinv : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv2.2
      have hmem : x * (v * x⁻¹ * v⁻¹) ∈ N :=
        N.mul_mem hxN (hNnorm v (hA4_le (Equiv.Perm.mem_alternatingGroup.mpr hvA)) x⁻¹ (N.inv_mem hxN))
      have h2eq : orderOf (x * (v * x⁻¹ * v⁻¹)) = 2 := by
        rw [hxinv, hvinv]; exact (orderOf_eq_two_iff_isOrd2 _).mpr hord2
      have h2dvd : 2 ∣ Nat.card N := by
        have h1 : orderOf (⟨x * (v * x⁻¹ * v⁻¹), hmem⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
        have h2 : orderOf (⟨x * (v * x⁻¹ * v⁻¹), hmem⟩ : N) = orderOf (x * (v * x⁻¹ * v⁻¹)) :=
          (Subgroup.orderOf_coe (⟨x * (v * x⁻¹ * v⁻¹), hmem⟩ : N)).symm
        rwa [h2, h2eq] at h1
      exact absurd (hNodd.of_dvd_nat h2dvd) (by decide)
    rcases s4_ord3_has_v4_conj_ord2 x hx3 with h1 | h2 | h3
    · exact hv_step _ (by decide) (by decide) h1
    · exact hv_step _ (by decide) (by decide) h2
    · exact hv_step _ (by decide) (by decide) h3
  · intro N hNG hNnorm ⟨gen, hgenN, hcyc⟩
    by_contra hne
    obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun y hy => hall y hy)
    have hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      obtain ⟨ka, rfl⟩ := hcyc a ha
      obtain ⟨kb, rfl⟩ := hcyc b hb
      rw [← pow_add, add_comm, pow_add]
    have huniq2 : ∀ a ∈ N, ∀ b ∈ N, isOrd2 a → isOrd2 b → a = b := by
      intro a ha b hb ha2 hb2
      obtain ⟨ka, rfl⟩ := hcyc a ha
      obtain ⟨kb, rfl⟩ := hcyc b hb
      exact cyclic_unique_involution gen ka kb
        ((orderOf_eq_two_iff_isOrd2 _).mpr ha2)
        ((orderOf_eq_two_iff_isOrd2 _).mpr hb2)
    have hc_step : ∀ c : Equiv.Perm (Fin 4), Equiv.Perm.sign c = 1 → isOrd3 c →
        (x * (c * x * (c * c)) ≠ (c * x * (c * c)) * x ∨
          (isOrd2 x ∧ isOrd2 (c * x * (c * c)) ∧ c * x * (c * c) ≠ x)) → False := by
      intro c hcA hc3 hbad
      have hcinv : c⁻¹ = c * c := inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using hc3.2)
      have hcxN : c * x * c⁻¹ ∈ N :=
        hNnorm c (hA4_le (Equiv.Perm.mem_alternatingGroup.mpr hcA)) x hxN
      rw [← hcinv] at hbad
      rcases hbad with hnc | ⟨h1, h2, hne'⟩
      · exact hnc (hcomm x hxN _ hcxN)
      · exact hne' (huniq2 _ hcxN x hxN h2 h1)
    rcases s4_nontrivial_has_a4_obstruction x hx1 with h1 | h2
    · exact hc_step _ (by decide) (by decide) h1
    · exact hc_step _ (by decide) (by decide) h2
  · rintro ⟨gen, _, hcyc⟩
    have h1 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ∈ G :=
      hA4_le (Equiv.Perm.mem_alternatingGroup.mpr (by decide))
    have h2 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3) ∈ G :=
      hA4_le (Equiv.Perm.mem_alternatingGroup.mpr (by decide))
    obtain ⟨k1, hk1⟩ := hcyc _ h1
    obtain ⟨k2, hk2⟩ := hcyc _ h2
    have hcomm : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) *
        (Equiv.swap 1 2 * Equiv.swap 2 3) =
        (Equiv.swap 1 2 * Equiv.swap 2 3) *
        (Equiv.swap 0 1 * Equiv.swap 1 2) := by
      rw [← hk1, ← hk2, ← pow_add, add_comm, pow_add]
    exact absurd hcomm (by decide)

/-- Any 3-cycle in `S_4` fixes a unique point and acts transitively on the other three. -/
theorem s4_isOrd3_orbit (σ : Equiv.Perm (Fin 4)) (hσ : isOrd3 σ) :
    ∃ x0 : Fin 4, σ x0 = x0 ∧ ∀ a b : Fin 4, a ≠ x0 → b ≠ x0 →
      b = a ∨ b = σ a ∨ b = (σ * σ) a := by
  revert σ hσ; decide

/-- Section 13.3 standalone finite-group fixed-point theorem:
if a subgroup `G ≤ S_4` admits a filtration `W ≤ I ≤ G` with `W ⊴ G`, `I ⊴ G`, `|W|` odd,
`I/W` cyclic, and `G/I` cyclic, and `G` contains an element `g` with `orderOf (s4ToS3 g) = 3`,
then `G` MUST fix a point in `Fin 4`. (The arithmetic application to a `k`-rational root,
rank-1 idempotent, and splitting of `B` at odd residue characteristic remains outside Lean.) -/
theorem s4_has_fixed_point_of_local_filtration (G W I : Subgroup (Equiv.Perm (Fin 4)))
    (hWI : W ≤ I) (hIG : I ≤ G)
    (hWnorm : ∀ g ∈ G, ∀ w ∈ W, g * w * g⁻¹ ∈ W)
    (hInorm : ∀ g ∈ G, ∀ i ∈ I, g * i * g⁻¹ ∈ I)
    (hWodd : Odd (Nat.card W))
    (hIW_cyc : ∃ gI ∈ I, ∀ x ∈ I, ∃ k : ℕ, ∃ w ∈ W, x = gI ^ k * w)
    (hGI_cyc : ∃ gG ∈ G, ∀ x ∈ G, ∃ k : ℕ, ∃ i ∈ I, x = gG ^ k * i)
    (h3 : ∃ g ∈ G, orderOf (s4ToS3 g) = 3) :
    ∃ x : Fin 4, ∀ g ∈ G, g x = x := by
  by_contra hnofix
  push Not at hnofix
  -- Step 1: Any `G ≤ S_4` containing a 3-cycle with no global fixed point is transitive on `Fin 4`.
  obtain ⟨g0, hg0G, hg0_ord⟩ := h3
  have hg0_3 : isOrd3 g0 :=
    s4_three_cycle_of_s4ToS3 g0 ((orderOf_eq_three_iff_isOrd3 _).mp hg0_ord)
  obtain ⟨x0, hx0_fix, horb⟩ := s4_isOrd3_orbit g0 hg0_3
  obtain ⟨h, hhG, hh_move⟩ := hnofix x0
  have hto_x0 : ∀ a : Fin 4, ∃ g ∈ G, g x0 = a := by
    intro a
    by_cases ha : a = x0
    · exact ⟨1, G.one_mem, by simp [ha]⟩
    · rcases horb (h x0) a hh_move ha with heq | heq | heq
      · exact ⟨h, hhG, heq.symm⟩
      · exact ⟨g0 * h, G.mul_mem hg0G hhG, by simpa [Equiv.Perm.mul_apply] using heq.symm⟩
      · exact ⟨(g0 * g0) * h, G.mul_mem (G.mul_mem hg0G hg0G) hhG, by
          simpa [Equiv.Perm.mul_apply] using heq.symm⟩
  have htrans : ∀ a b : Fin 4, ∃ g ∈ G, g a = b := by
    intro a b
    obtain ⟨ga, hga, hga_eq⟩ := hto_x0 a
    obtain ⟨gb, hgb, hgb_eq⟩ := hto_x0 b
    refine ⟨gb * ga⁻¹, G.mul_mem hgb (G.inv_mem hga), ?_⟩
    change gb (ga⁻¹ a) = b
    rw [← hga_eq]
    have hinv_ga : ga⁻¹ (ga x0) = x0 := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hinv_ga, hgb_eq]
  -- Step 2: Apply `s4_transitive_with_three_cycle_properties`: `W = ⊥`, then `I = ⊥`, then `G` cyclic!
  have hprops := s4_transitive_with_three_cycle_properties G htrans ⟨g0, hg0G, hg0_ord⟩
  have hWbot : W = ⊥ := hprops.2.1 W (hWI.trans hIG) hWnorm hWodd
  have hIcyc : ∃ gI ∈ I, ∀ x ∈ I, ∃ k : ℕ, gI ^ k = x := by
    obtain ⟨gI, hgI, hgen⟩ := hIW_cyc
    refine ⟨gI, hgI, fun x hx => ?_⟩
    obtain ⟨k, w, hw, hxw⟩ := hgen x hx
    rw [hWbot] at hw
    have hw1 : w = 1 := hw
    exact ⟨k, by rw [hxw, hw1, mul_one]⟩
  have hIbot : I = ⊥ := hprops.2.2.1 I hIG hInorm hIcyc
  have hGcyc : ∃ gG ∈ G, ∀ x ∈ G, ∃ k : ℕ, gG ^ k = x := by
    obtain ⟨gG, hgG, hgen⟩ := hGI_cyc
    refine ⟨gG, hgG, fun x hx => ?_⟩
    obtain ⟨k, i, hi, hxi⟩ := hgen x hx
    rw [hIbot] at hi
    have hi1 : i = 1 := hi
    exact ⟨k, by rw [hxi, hi1, mul_one]⟩
  exact hprops.2.2.2 hGcyc

/-! ### 5. Section 13.4: Lattice Obstruction at Large Inner Places -/

theorem lattice_obstruction_nonzero_proper {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    (ϖ : R) (P : Submodule R T)
    (hϖ : ∀ x : T, ϖ • x ∈ P)
    (w₁ w₂ : T) (hw₁ : w₁ ∈ P) (hw₁_nmem : ∀ x : T, w₁ ≠ ϖ • x)
    (hw₂_nmem : w₂ ∉ P) :
    let ϖT : Submodule R T := LinearMap.range (LinearMap.lsmul R T ϖ)
    let imgP : Submodule R (T ⧸ ϖT) := P.map ϖT.mkQ
    imgP ≠ ⊥ ∧ imgP ≠ ⊤ := by
  intro ϖT imgP
  constructor
  · intro hbot
    have hmem : ϖT.mkQ w₁ ∈ imgP := Submodule.mem_map_of_mem hw₁
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    rcases hmem with ⟨x, hx⟩
    exact hw₁_nmem x hx.symm
  · intro htop
    have hmem : ϖT.mkQ w₂ ∈ imgP := by rw [htop]; trivial
    rcases Submodule.mem_map.mp hmem with ⟨p, hp, heq⟩
    have hsub : w₂ - p ∈ ϖT := (Submodule.Quotient.eq ϖT).mp heq.symm
    rcases hsub with ⟨x, hx⟩
    have hw₂ : w₂ = p + ϖ • x := eq_add_of_sub_eq' hx.symm
    rw [hw₂] at hw₂_nmem
    exact hw₂_nmem (P.add_mem hp (hϖ x))

/-- Section 13.4 concrete matrix `Π ∈ M_e(R)`:
superdiagonal `1`s and bottom-left `ϖ`, satisfying `Π^e = ϖ I_e` and (for `e ≥ 2`, such as
`e = 2, 4`) `tr Π = 0`. -/
def cyclicUniformizerMat {R : Type*} [CommRing R] (e : ℕ) (ϖ : R) : Matrix (Fin e) (Fin e) R :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then 1
    else if i.val + 1 = e ∧ j.val = 0 then ϖ
    else 0

/-- Section 13.4 concrete trace-zero diagonal matrix `U = diag(1, -1, 0, ...) ∈ M_e(R)` (`e ≥ 2`)
with a unit diagonal entry `1` (lying outside the radical submodule; note `U` is singular for `e = 4`). -/
def cyclicTraceZeroUnit {R : Type*} [CommRing R] (e : ℕ) : Matrix (Fin e) (Fin e) R :=
  Matrix.diagonal fun i : Fin e =>
    if i.val = 0 then (1 : R) else if i.val = 1 then -1 else 0

/-- Section 13.4 matrix-submodule obstruction inside `M_e(R)` for `e ∈ {2, 4}`:
constructs concrete witnesses `Π` (`Π^e = ϖ I_e`, `tr Π = 0`, `Π ∈ 𝒫 \ ϖ 𝒯`) and
`U = diag(1, -1, 0, ...)` (`tr U = 0`, `U ∈ 𝒯 \ 𝒫`, with unit entry `1` outside `ϖR`) and
proves via `lattice_obstruction_nonzero_proper` that the image of `𝒫` in `𝒯 / ϖ 𝒯` is nonzero
and proper for every commutative ring `R` and non-unit `ϖ : R`. -/
theorem cyclic_div_alg_lattice_obstruction {R : Type*} [CommRing R] (ϖ : R) (hϖ_nu : ¬ IsUnit ϖ)
    (e : ℕ) (he : e = 2 ∨ e = 4) :
    let T := cyclicOrderTraceZeroSubmodule R ϖ e
    let P := cyclicOrderRadicalSubmodule R ϖ e
    let ϖT : Submodule R T := LinearMap.range (LinearMap.lsmul R T ϖ)
    (cyclicUniformizerMat e ϖ) ^ e = ϖ • (1 : Matrix (Fin e) (Fin e) R) ∧
    (cyclicUniformizerMat e ϖ).trace = 0 ∧
    (cyclicTraceZeroUnit (R := R) e).trace = 0 ∧
    P.map ϖT.mkQ ≠ ⊥ ∧ P.map ϖT.mkQ ≠ ⊤ := by
  intro T P ϖT
  have he2 : 2 ≤ e := by rcases he with rfl | rfl <;> decide
  have hPi_pow : (cyclicUniformizerMat e ϖ) ^ e = ϖ • (1 : Matrix (Fin e) (Fin e) R) := by
    rcases he with rfl | rfl
    · rw [sq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [cyclicUniformizerMat, Matrix.mul_apply, Fin.sum_univ_two]
    · have h4 : (cyclicUniformizerMat 4 ϖ) ^ 4 =
          ((cyclicUniformizerMat 4 ϖ) * (cyclicUniformizerMat 4 ϖ)) *
          ((cyclicUniformizerMat 4 ϖ) * (cyclicUniformizerMat 4 ϖ)) := by
        simp [pow_succ, pow_zero, mul_assoc]
      rw [h4]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [cyclicUniformizerMat, Matrix.mul_apply, Fin.sum_univ_four]
  have hPi_tr : (cyclicUniformizerMat e ϖ).trace = 0 := by
    rcases he with rfl | rfl
    · simp [cyclicUniformizerMat, Matrix.trace, Fin.sum_univ_two]
    · simp [cyclicUniformizerMat, Matrix.trace, Fin.sum_univ_four]
  have hU_tr : (cyclicTraceZeroUnit (R := R) e).trace = 0 := by
    rcases he with rfl | rfl
    · simp [cyclicTraceZeroUnit, Matrix.trace, Matrix.diagonal, Fin.sum_univ_two]
    · simp [cyclicTraceZeroUnit, Matrix.trace, Matrix.diagonal, Fin.sum_univ_four]
  have hPi_T : cyclicUniformizerMat e ϖ ∈ T := by
    refine ⟨hPi_tr, fun i j hij => ?_⟩
    have hne : i.val + 1 ≠ j.val := by have : j.val < i.val := hij; omega
    simp only [cyclicUniformizerMat, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩
  have hU_T : cyclicTraceZeroUnit (R := R) e ∈ T := by
    refine ⟨hU_tr, fun i j hij => ?_⟩
    have hne : i ≠ j := ne_of_gt hij
    exact ⟨0, by simp [cyclicTraceZeroUnit, Matrix.diagonal, hne]⟩
  let w₁ : T := ⟨cyclicUniformizerMat e ϖ, hPi_T⟩
  let w₂ : T := ⟨cyclicTraceZeroUnit (R := R) e, hU_T⟩
  have hϖP : ∀ x : T, ϖ • x ∈ P := fun x i j _ => ⟨x.1 i j, rfl⟩
  have hw₁_P : w₁ ∈ P := fun i j hij => by
    have hne : i.val + 1 ≠ j.val := by have : j.val ≤ i.val := hij; omega
    change ∃ r : R, cyclicUniformizerMat e ϖ i j = ϖ * r
    simp only [cyclicUniformizerMat, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩
  have hw₁_nmem : ∀ x : T, w₁ ≠ ϖ • x := by
    intro x hEq
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val hEq) ⟨0, by omega⟩) ⟨1, by omega⟩
    change cyclicUniformizerMat e ϖ ⟨0, by omega⟩ ⟨1, by omega⟩ =
      ϖ * x.1 ⟨0, by omega⟩ ⟨1, by omega⟩ at h01
    simp only [cyclicUniformizerMat, Matrix.of_apply, Nat.zero_add, ↓reduceIte] at h01
    exact hϖ_nu (isUnit_iff_exists_inv.mpr ⟨x.1 ⟨0, by omega⟩ ⟨1, by omega⟩, h01.symm⟩)
  have hw₂_nmem : w₂ ∉ P := by
    intro hmem
    obtain ⟨r, hr⟩ := hmem ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl
    change cyclicTraceZeroUnit (R := R) e ⟨0, by omega⟩ ⟨0, by omega⟩ = ϖ * r at hr
    simp only [cyclicTraceZeroUnit, Matrix.diagonal_apply_eq, ↓reduceIte] at hr
    exact hϖ_nu (isUnit_iff_exists_inv.mpr ⟨r, hr.symm⟩)
  have hobs := lattice_obstruction_nonzero_proper ϖ P hϖP w₁ w₂ hw₁_P hw₁_nmem hw₂_nmem
  exact ⟨hPi_pow, hPi_tr, hU_tr, hobs.1, hobs.2⟩

end

end SympRank6.LocalCubics
