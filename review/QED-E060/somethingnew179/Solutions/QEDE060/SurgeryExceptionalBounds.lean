import Solutions.QEDE060.MarkedPairingSurgery
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Exceptional pairings in the two-vertex surgery

Fixing the central pair leaves a uniform perfect pairing of the free stubs.
The exceptional events are finite unions of prescribed-pair events on that
remaining set.
-/

open Finset Filter
open scoped Topology

namespace OpenProblems.QEDE060.SurgeryExceptional

open PerfectPairing

variable {α β : Type*}

abbrev ActiveStub := Fin 4 × Bool
abbrev FreeStub (α : Type*) := α ⊕ ActiveStub

private def pairEmbedding (a b : α) (hne : a ≠ b) : Fin 1 × Bool ↪ α :=
  ⟨fun x => if x.2 then b else a, by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases u <;> cases v <;> simp_all⟩

private noncomputable def splitStubEquiv (α : Type*) :
    (FreeStub α ⊕ Bool) ≃ (α ⊕ NewSurgeryStub) :=
  (Equiv.sumAssoc α ActiveStub Bool).trans ((Equiv.refl α).sumCongr surgeryStubEquiv)

private def centralStub (α : Type*) (b : Bool) : α ⊕ NewSurgeryStub :=
  Sum.inr (if b then 1 else 0, 4)

private def centralEmbedding (α : Type*) : Fin 1 × Bool ↪ (α ⊕ NewSurgeryStub) :=
  pairEmbedding (centralStub α false) (centralStub α true) (by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (Sum.inr_injective h)))

private theorem centralEmbedding_apply (α : Type*) (j : Fin 1) (b : Bool) :
    centralEmbedding α (j, b) = splitStubEquiv α (Sum.inr b) := by
  cases b <;> rfl

private noncomputable def freeToComplement (α : Type*) :
    FreeStub α ≃ ((Set.range (centralEmbedding α))ᶜ : Set (α ⊕ NewSurgeryStub)) :=
  Equiv.ofBijective (fun x => ⟨splitStubEquiv α (Sum.inl x), by
    rintro ⟨⟨j, b⟩, h⟩
    rw [centralEmbedding_apply] at h
    exact Sum.inr_ne_inl ((splitStubEquiv α).injective h)⟩) (by
    constructor
    · intro a b h
      exact Sum.inl_injective ((splitStubEquiv α).injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨a | b, h⟩ := (splitStubEquiv α).surjective x.val
      · exact ⟨a, Subtype.ext h⟩
      · exact False.elim (x.property ⟨(0, b), (centralEmbedding_apply α 0 b).trans h⟩))

/-- Configurations conditioned to contain the prescribed central pair. -/
abbrev CenteredPairings (α : Type*) :=
  {p : PerfectPairing (α ⊕ NewSurgeryStub) //
    p.val (Sum.inr (0, 4)) = Sum.inr (1, 4)}

private theorem central_prescribed_iff (p : PerfectPairing (α ⊕ NewSurgeryStub)) :
    (∀ x : Set.range (centralEmbedding α),
      p.val x = ((prescribed (centralEmbedding α)).val x).val) ↔
      p.val (Sum.inr (0, 4)) = Sum.inr (1, 4) :=
  (prescribed_iff (centralEmbedding α) p).trans ⟨fun h => h 0, fun h _ => h⟩

/-- Conditional configurations are exactly the perfect pairings of the free stubs. -/
noncomputable def centeredFreeEquiv (α : Type*) : CenteredPairings α ≃ PerfectPairing (FreeStub α) :=
  ((Equiv.subtypeEquivRight central_prescribed_iff).symm.trans
    (completionsEquiv (prescribed (centralEmbedding α)))).trans
      (relabelEquiv (freeToComplement α).symm)

private theorem centeredFreeEquiv_partner (q : CenteredPairings α) (a : FreeStub α) :
    splitStubEquiv α (Sum.inl ((centeredFreeEquiv α q).val a)) =
      q.val.val (splitStubEquiv α (Sum.inl a)) := by
  let e := freeToComplement α
  let p := (Equiv.subtypeEquivRight central_prescribed_iff).symm q
  change (e ((relabelEquiv e.symm (completionsEquiv (prescribed (centralEmbedding α)) p)).val a)).val = _
  rw [relabelEquiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

theorem centeredFreeEquiv_old_partner_iff (q : CenteredPairings α) (a : ActiveStub) (x : α) :
    (centeredFreeEquiv α q).val (Sum.inr a) = Sum.inl x ↔
      q.val.val (Sum.inr (surgeryLinkStub a)) = Sum.inl x := by
  change _ ↔ q.val.val (splitStubEquiv α (Sum.inl (Sum.inr a))) =
    splitStubEquiv α (Sum.inl (Sum.inl x))
  rw [← centeredFreeEquiv_partner q]
  simp only [Equiv.apply_eq_iff_eq, Sum.inl.injEq]

/-- All active stubs have old partners. -/
def Ready (q : CenteredPairings α) : Prop :=
  ∀ a : ActiveStub, ∃ x : α, q.val.val (Sum.inr (surgeryLinkStub a)) = Sum.inl x

private def freeReady (q : PerfectPairing (FreeStub α)) : Prop :=
  ∀ a : ActiveStub, ∃ x : α, q.val (Sum.inr a) = Sum.inl x

private theorem ready_iff_free {q : CenteredPairings α} :
    Ready q ↔ freeReady (centeredFreeEquiv α q) := by
  unfold Ready freeReady
  simp only [centeredFreeEquiv_old_partner_iff]

/-- Uniform fraction of a finite event. Applied to `CenteredPairings`, this
is conditional on the fixed central pair. -/
noncomputable def uniformEventFraction (E : Set α) : ℝ := (E.ncard : ℝ) / Nat.card α

theorem fraction_nonneg (E : Set α) : 0 ≤ uniformEventFraction E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fraction_mono [Finite α] {E F : Set α} (h : E ⊆ F) :
    uniformEventFraction E ≤ uniformEventFraction F :=
  div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h) (Nat.cast_nonneg _)

theorem fraction_iUnion_le [Fintype β] (E : β → Set α) :
    uniformEventFraction (⋃ i, E i) ≤ ∑ i, uniformEventFraction (E i) := by
  unfold uniformEventFraction
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Set.ncard_iUnion_le_of_fintype E)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem fraction_equiv (e : α ≃ β) (E : Set β) :
    uniformEventFraction (e ⁻¹' E) = uniformEventFraction E := by
  unfold uniformEventFraction
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e]
  change (Nat.card {a // e a ∈ E} : ℝ) / Nat.card β = (Nat.card E : ℝ) / Nat.card β
  rw [Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ E)))]

theorem fraction_pair [Fintype α] {k : ℕ} (hα : Fintype.card α = 2 * (k + 1))
    {a b : α} (hne : a ≠ b) :
    uniformEventFraction {p : PerfectPairing α | p.val a = b} = (2 * (k : ℝ) + 1)⁻¹ := by
  let e := pairEmbedding a b hne
  have he (p : PerfectPairing α) : (∀ j, p.val (e (j, false)) = e (j, true)) ↔ p.val a = b :=
    ⟨fun h => h 0, fun h _ => h⟩
  rw [uniformEventFraction, ← Nat.card_coe_set_eq]
  change (Nat.card {p : PerfectPairing α // p.val a = b} : ℝ) / _ = _
  rw [← Nat.card_congr (Equiv.subtypeEquivRight he)]
  simpa only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, add_zero] using
    prescribed_fraction e hα

abbrev OldStub (m : ℕ) := Fin (2 * m) × Fin 5

private def activeKey (a : ActiveStub) : ℕ := 2 * a.1.val + a.2.toNat

private theorem activeKey_injective : Function.Injective activeKey := by decide

private abbrev ActivePairs := {a : ActiveStub × ActiveStub // activeKey a.1 < activeKey a.2}

private theorem card_activePairs : Fintype.card ActivePairs = 28 := by decide

private theorem activePair_ne (a : ActivePairs) : a.val.1 ≠ a.val.2 :=
  fun h => (ne_of_lt a.property) (congrArg activeKey h)

private def activePairEvent (m : ℕ) (a : ActivePairs) : Set (PerfectPairing (FreeStub (OldStub m))) :=
  {p | p.val (Sum.inr a.val.1) = Sum.inr a.val.2}

private theorem fraction_activePairEvent (m : ℕ) (a : ActivePairs) :
    uniformEventFraction (activePairEvent m a) = (10 * (m : ℝ) + 7)⁻¹ := by
  have hcard : Fintype.card (FreeStub (OldStub m)) = 2 * ((5 * m + 3) + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  unfold activePairEvent
  rw [fraction_pair hcard (fun h => activePair_ne a (Sum.inr_injective h))]
  push_cast
  congr 1
  ring

private theorem fraction_free_not_ready_le (m : ℕ) :
    uniformEventFraction {p : PerfectPairing (FreeStub (OldStub m)) | ¬freeReady p} ≤
      28 / (10 * (m : ℝ) + 7) := by
  have hsub : {p : PerfectPairing (FreeStub (OldStub m)) | ¬freeReady p} ⊆ ⋃ a, activePairEvent m a := by
    intro p hp
    change ¬freeReady p at hp
    unfold freeReady at hp
    push Not at hp
    obtain ⟨a, ha⟩ := hp
    cases hb : p.val (Sum.inr a) with
    | inl x => exact False.elim (ha x hb)
    | inr b =>
      have hne : a ≠ b := by
        intro he
        subst b
        exact p.property.2 _ hb
      rcases lt_or_gt_of_ne (fun he => hne (activeKey_injective he)) with hl | hl
      · exact Set.mem_iUnion.2 ⟨⟨(a, b), hl⟩, hb⟩
      · refine Set.mem_iUnion.2 ⟨⟨(b, a), hl⟩, ?_⟩
        change p.val (Sum.inr b) = Sum.inr a
        rw [← hb, p.involutive]
  calc
    _ ≤ uniformEventFraction (⋃ a, activePairEvent m a) := fraction_mono hsub
    _ ≤ ∑ a, uniformEventFraction (activePairEvent m a) := fraction_iUnion_le _
    _ = _ := by
      simp only [fraction_activePairEvent, sum_const, card_univ, card_activePairs,
        nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv]

/-- Conditional probability that some active stub lacks an old partner. -/
theorem fraction_not_ready_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (OldStub m) | ¬Ready q} ≤
      28 / (10 * (m : ℝ) + 7) := by
  have hEq : {q : CenteredPairings (OldStub m) | ¬Ready q} =
      centeredFreeEquiv (OldStub m) ⁻¹' {p | ¬freeReady p} := by
    ext q
    change ¬Ready q ↔ ¬freeReady (centeredFreeEquiv (OldStub m) q)
    rw [ready_iff_free]
  rw [hEq, fraction_equiv]
  exact fraction_free_not_ready_le m

private def chooseTwo (a b : α) (j : Fin 2) : α := if j = 0 then a else b

private theorem chooseTwo_injective {a b : α} (hne : a ≠ b) :
    Function.Injective (chooseTwo a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [chooseTwo]

private def twoLinkEmbedding {ι : Type*} {a b : ι} {x y : α} (hab : a ≠ b) (hxy : x ≠ y) :
    Fin 2 × Bool ↪ α ⊕ ι :=
  ⟨fun z => if z.2 then Sum.inl (chooseTwo x y z.1) else Sum.inr (chooseTwo a b z.1), by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    cases u <;> cases v
    · exact Prod.ext (chooseTwo_injective hab (Sum.inr_injective h)) rfl
    · exact False.elim (Sum.inr_ne_inl h)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact Prod.ext (chooseTwo_injective hxy (Sum.inl_injective h)) rfl⟩

theorem fraction_two_links {ι : Type*} [Fintype ι] [Fintype α] {k : ℕ}
    (hCard : Fintype.card (α ⊕ ι) = 2 * (k + 2))
    {a b : ι} {x y : α} (hab : a ≠ b) (hxy : x ≠ y) :
    uniformEventFraction {p : PerfectPairing (α ⊕ ι) |
      p.val (Sum.inr a) = Sum.inl x ∧ p.val (Sum.inr b) = Sum.inl y} =
      ((2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1))⁻¹ := by
  let e := twoLinkEmbedding hab hxy
  have he (p : PerfectPairing (α ⊕ ι)) :
      (∀ j, p.val (e (j, false)) = e (j, true)) ↔
        p.val (Sum.inr a) = Sum.inl x ∧ p.val (Sum.inr b) = Sum.inl y := by
    refine ⟨fun h => ⟨h 0, h 1⟩, fun h j => ?_⟩
    fin_cases j
    · exact h.1
    · exact h.2
  rw [uniformEventFraction, ← Nat.card_coe_set_eq]
  change (Nat.card {p : PerfectPairing (α ⊕ ι) //
    p.val (Sum.inr a) = Sum.inl x ∧ p.val (Sum.inr b) = Sum.inl y} : ℝ) / _ = _
  rw [← Nat.card_congr (Equiv.subtypeEquivRight he)]
  simpa only [prod_range_succ, prod_range_zero, one_mul, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero] using
    prescribed_fraction e hCard

/-- Distinct active stubs do not have partners at the same old vertex. -/
def OldMatesDistinct {n : ℕ} (q : CenteredPairings (Fin n × Fin 5)) : Prop :=
  ∀ a b : ActiveStub, a ≠ b → ∀ (u : Fin n) (i j : Fin 5),
    ¬ (q.val.val (Sum.inr (surgeryLinkStub a)) = Sum.inl (u, i) ∧
      q.val.val (Sum.inr (surgeryLinkStub b)) = Sum.inl (u, j))

private def freeOldMatesDistinct {n : ℕ} (q : PerfectPairing (FreeStub (Fin n × Fin 5))) : Prop :=
  ∀ a b : ActiveStub, a ≠ b → ∀ (u : Fin n) (i j : Fin 5),
    ¬ (q.val (Sum.inr a) = Sum.inl (u, i) ∧ q.val (Sum.inr b) = Sum.inl (u, j))

private theorem oldMatesDistinct_iff_free {n : ℕ} (q : CenteredPairings (Fin n × Fin 5)) :
    OldMatesDistinct q ↔ freeOldMatesDistinct (centeredFreeEquiv _ q) := by
  unfold OldMatesDistinct freeOldMatesDistinct
  simp only [centeredFreeEquiv_old_partner_iff]

abbrev SlotPairs := {a : Fin 5 × Fin 5 // a.1 ≠ a.2}

theorem card_slotPairs : Fintype.card SlotPairs = 20 := by decide

private abbrev CollisionIndex (m : ℕ) := ActivePairs × Fin (2 * m) × SlotPairs

private def collisionEvent (m : ℕ) (k : CollisionIndex m) : Set (PerfectPairing (FreeStub (OldStub m))) :=
  {p | p.val (Sum.inr k.1.val.1) = Sum.inl (k.2.1, k.2.2.val.1) ∧
    p.val (Sum.inr k.1.val.2) = Sum.inl (k.2.1, k.2.2.val.2)}

private theorem fraction_collisionEvent (m : ℕ) (k : CollisionIndex m) :
    uniformEventFraction (collisionEvent m k) =
      ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5))⁻¹ := by
  have hCard : Fintype.card (FreeStub (OldStub m)) = 2 * ((5 * m + 2) + 2) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  unfold collisionEvent
  rw [fraction_two_links hCard (activePair_ne k.1)
    (fun h => k.2.2.property (congrArg Prod.snd h))]
  push_cast
  congr 1
  ring

private theorem fraction_free_old_collision_le (m : ℕ) :
    uniformEventFraction {p : PerfectPairing (FreeStub (OldStub m)) | ¬freeOldMatesDistinct p} ≤
      1120 * (m : ℝ) / ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5)) := by
  have hsub : {p : PerfectPairing (FreeStub (OldStub m)) | ¬freeOldMatesDistinct p} ⊆
      ⋃ k, collisionEvent m k := by
    intro p hp
    change ¬freeOldMatesDistinct p at hp
    unfold freeOldMatesDistinct at hp
    push Not at hp
    obtain ⟨a, b, hab, u, i, j, ha, hb⟩ := hp
    have hij : i ≠ j := by
      intro h
      subst j
      exact hab (Sum.inr_injective (p.val.injective (ha.trans hb.symm)))
    rcases lt_or_gt_of_ne (fun he => hab (activeKey_injective he)) with hl | hl
    · exact Set.mem_iUnion.2 ⟨(⟨(a, b), hl⟩, u, ⟨(i, j), hij⟩), ha, hb⟩
    · exact Set.mem_iUnion.2 ⟨(⟨(b, a), hl⟩, u, ⟨(j, i), hij.symm⟩), hb, ha⟩
  calc
    _ ≤ uniformEventFraction (⋃ k, collisionEvent m k) := fraction_mono hsub
    _ ≤ ∑ k, uniformEventFraction (collisionEvent m k) := fraction_iUnion_le _
    _ = _ := by
      simp only [fraction_collisionEvent, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        card_activePairs, card_slotPairs, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
      ring

/-- Conditional probability of two active stubs meeting the same old vertex. -/
theorem fraction_old_collision_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (OldStub m) | ¬OldMatesDistinct q} ≤
      1120 * (m : ℝ) / ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5)) := by
  have hEq : {q : CenteredPairings (OldStub m) | ¬OldMatesDistinct q} =
      centeredFreeEquiv (OldStub m) ⁻¹' {p | ¬freeOldMatesDistinct p} := by
    ext q
    change ¬OldMatesDistinct q ↔ ¬freeOldMatesDistinct (centeredFreeEquiv (OldStub m) q)
    rw [oldMatesDistinct_iff_free]
  rw [hEq, fraction_equiv]
  exact fraction_free_old_collision_le m

/-- A joint bound for the two exceptional events. -/
theorem fraction_bad_surgery_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (OldStub m) | ¬ (Ready q ∧ OldMatesDistinct q)} ≤
      140 / (10 * (m : ℝ) + 7) := by
  have hEq : {q : CenteredPairings (OldStub m) | ¬ (Ready q ∧ OldMatesDistinct q)} =
      {q | ¬Ready q} ∪ {q | ¬OldMatesDistinct q} := by
    classical
    ext q
    exact not_and_or
  have hu : uniformEventFraction ({q : CenteredPairings (OldStub m) | ¬Ready q} ∪
      {q | ¬OldMatesDistinct q}) ≤
      uniformEventFraction {q : CenteredPairings (OldStub m) | ¬Ready q} +
        uniformEventFraction {q : CenteredPairings (OldStub m) | ¬OldMatesDistinct q} := by
    unfold uniformEventFraction
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le _ _) (Nat.cast_nonneg _)
  have h₇ : (0 : ℝ) < 10 * (m : ℝ) + 7 := by positivity
  have h₅ : (0 : ℝ) < 10 * (m : ℝ) + 5 := by positivity
  have hc : 1120 * (m : ℝ) / ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5)) ≤
      112 / (10 * (m : ℝ) + 7) := by
    rw [mul_comm (10 * (m : ℝ) + 7) (10 * (m : ℝ) + 5), ← div_div]
    apply div_le_div_of_nonneg_right _ h₇.le
    apply (div_le_iff₀ h₅).2
    linarith
  rw [hEq]
  exact hu.trans ((add_le_add (fraction_not_ready_le m) ((fraction_old_collision_le m).trans hc)).trans_eq
    (by rw [← add_div]; norm_num))

private theorem tendsto_constant_div (c : ℝ) :
    Tendsto (fun m : ℕ => c / (10 * (m : ℝ) + 7)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 10 * (m : ℝ) + 7) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h)

theorem tendsto_fraction_bad_surgery :
    Tendsto (fun m : ℕ => uniformEventFraction
      {q : CenteredPairings (OldStub m) | ¬ (Ready q ∧ OldMatesDistinct q)}) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => fraction_nonneg _)
    (Eventually.of_forall fraction_bad_surgery_le) (tendsto_constant_div 140)

private theorem card_centered_pos (m : ℕ) : 0 < Nat.card (CenteredPairings (OldStub m)) := by
  have hCard : Fintype.card (FreeStub (OldStub m)) = 2 * (5 * m + 4) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [Nat.card_congr (centeredFreeEquiv _), card_eq_prod_odd hCard]
  exact prod_pos fun _ _ => by omega

private theorem fraction_eq_one_sub_compl [Finite α] (E : Set α) (hα : 0 < Nat.card α) :
    uniformEventFraction E = 1 - uniformEventFraction Eᶜ := by
  apply eq_sub_of_add_eq
  unfold uniformEventFraction
  rw [← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl,
    div_self (Nat.cast_ne_zero.mpr hα.ne')]

/-- With probability tending to one, all eight active stubs have old
partners on distinct vertices, conditional on the central pair. -/
theorem tendsto_fraction_ready_distinct :
    Tendsto (fun m : ℕ => uniformEventFraction
      {q : CenteredPairings (OldStub m) | Ready q ∧ OldMatesDistinct q}) atTop (𝓝 1) := by
  have h (m : ℕ) : uniformEventFraction {q : CenteredPairings (OldStub m) | Ready q ∧ OldMatesDistinct q} =
      1 - uniformEventFraction {q : CenteredPairings (OldStub m) | ¬ (Ready q ∧ OldMatesDistinct q)} :=
    fraction_eq_one_sub_compl _ (card_centered_pos m)
  simp_rw [h]
  simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_fraction_bad_surgery

/-- An old edge already joins two old neighbours whose stubs would be re-paired. -/
def RestoredEdgeException {n : ℕ} (q : CenteredPairings (Fin n × Fin 5)) : Prop :=
  ∃ (j : Fin 4) (u v : Fin n) (i i' k k' : Fin 5), u ≠ v ∧ i ≠ i' ∧ k ≠ k' ∧
    q.val.val (Sum.inr (surgeryLinkStub (j, false))) = Sum.inl (u, i) ∧
    q.val.val (Sum.inr (surgeryLinkStub (j, true))) = Sum.inl (v, k) ∧
    q.val.val (Sum.inl (u, i')) = Sum.inl (v, k')

abbrev TriangleIndex (n : ℕ) (r : ℕ := 4) := Fin r × {uv : Fin n × Fin n // uv.1 ≠ uv.2} × SlotPairs × SlotPairs

private def triangleLabel {n r : ℕ} (k : TriangleIndex n r) (z : Fin 3 × Bool) :
    (Fin n × Fin 5) ⊕ (Fin r × Bool) :=
  match z.1.val, z.2 with
  | 0, false => Sum.inr (k.1, false)
  | 0, true => Sum.inl (k.2.1.val.1, k.2.2.1.val.1)
  | 1, false => Sum.inr (k.1, true)
  | 1, true => Sum.inl (k.2.1.val.2, k.2.2.2.val.1)
  | _, false => Sum.inl (k.2.1.val.1, k.2.2.1.val.2)
  | _, true => Sum.inl (k.2.1.val.2, k.2.2.2.val.2)

def triangleEmbedding {n r : ℕ} (k : TriangleIndex n r) : Fin 3 × Bool ↪ (Fin n × Fin 5) ⊕ (Fin r × Bool) :=
  ⟨triangleLabel k, by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have huv := k.2.1.property
    have hvu := Ne.symm huv
    have his := k.2.2.1.property
    have hsi := Ne.symm his
    have hks := k.2.2.2.property
    have hsk := Ne.symm hks
    fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp_all [triangleLabel]⟩

def triangleEvent {n r : ℕ} (k : TriangleIndex n r) :
    Set (PerfectPairing ((Fin n × Fin 5) ⊕ (Fin r × Bool))) :=
  {p | ∀ j, p.val (triangleEmbedding k (j, false)) = triangleEmbedding k (j, true)}

private theorem fraction_triangleEvent (m : ℕ) (k : TriangleIndex (2 * m)) :
    uniformEventFraction (triangleEvent k) =
      ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5) * (10 * (m : ℝ) + 3))⁻¹ := by
  have hCard : Fintype.card (FreeStub (OldStub m)) = 2 * ((5 * m + 1) + 3) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [uniformEventFraction, ← Nat.card_coe_set_eq]
  change (Nat.card {p : PerfectPairing (FreeStub (OldStub m)) //
    ∀ j, p.val (triangleEmbedding k (j, false)) = triangleEmbedding k (j, true)} : ℝ) / _ = _
  rw [prescribed_fraction (triangleEmbedding k) hCard]
  simp only [prod_range_succ, prod_range_zero, one_mul, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero]
  push_cast
  congr 1
  ring

/-- The deletion of a central prescribed pair preserves the old-old links. -/
theorem centeredFreeEquiv_old_old_iff (q : CenteredPairings α) (x y : α) :
    (centeredFreeEquiv α q).val (Sum.inl x) = Sum.inl y ↔ q.val.val (Sum.inl x) = Sum.inl y := by
  change _ ↔ q.val.val (splitStubEquiv α (Sum.inl (Sum.inl x))) =
    splitStubEquiv α (Sum.inl (Sum.inl y))
  rw [← centeredFreeEquiv_partner q]
  simp only [Equiv.apply_eq_iff_eq, Sum.inl.injEq]

/-- Conditional probability of at least one restored edge duplicating an old edge. -/
theorem fraction_restoredEdge_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (OldStub m) | RestoredEdgeException q} ≤
      6400 * (m : ℝ)^2 / ((10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5) * (10 * (m : ℝ) + 3)) := by
  classical
  let E := ⋃ k : TriangleIndex (2 * m), triangleEvent k
  have hsub : {q : CenteredPairings (OldStub m) | RestoredEdgeException q} ⊆
      centeredFreeEquiv (OldStub m) ⁻¹' E := by
    intro q hq
    obtain ⟨j, u, v, i, i', k, k', hv, hi, hk, h0, h1, h2⟩ := hq
    apply Set.mem_iUnion.2
    refine ⟨(j, ⟨(u, v), hv⟩, ⟨(i, i'), hi⟩, ⟨(k, k'), hk⟩), fun s => ?_⟩
    fin_cases s
    · exact (centeredFreeEquiv_old_partner_iff q (j, false) (u, i)).mpr h0
    · exact (centeredFreeEquiv_old_partner_iff q (j, true) (v, k)).mpr h1
    · exact (centeredFreeEquiv_old_old_iff q (u, i') (v, k')).mpr h2
  have huv : Fintype.card {uv : Fin (2 * m) × Fin (2 * m) // uv.1 ≠ uv.2} ≤ (2 * m)^2 := by
    have h := Fintype.card_le_of_injective _
      (Subtype.val_injective (p := fun uv : Fin (2 * m) × Fin (2 * m) => uv.1 ≠ uv.2))
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using h
  have hcard : Fintype.card (TriangleIndex (2 * m)) ≤ 6400 * m^2 := by
    simp only [TriangleIndex, Fintype.card_prod, Fintype.card_fin, card_slotPairs]
    calc
      _ ≤ 4 * ((2 * m)^2 * (20 * 20)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (20 * 20) huv)
      _ = 6400 * m^2 := by ring
  calc
    _ ≤ uniformEventFraction (centeredFreeEquiv (OldStub m) ⁻¹' E) := fraction_mono hsub
    _ = uniformEventFraction E := fraction_equiv _ _
    _ ≤ ∑ k : TriangleIndex (2 * m), uniformEventFraction (triangleEvent k) := fraction_iUnion_le _
    _ ≤ _ := by
      simp only [fraction_triangleEvent, sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard

/-- The three local surgery exceptions have conditional probability (O(1/m)). -/
theorem fraction_not_surgeryGeometry_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (OldStub m) |
      ¬ (Ready q ∧ OldMatesDistinct q ∧ ¬ RestoredEdgeException q)} ≤ 204 / (10 * (m : ℝ) + 7) := by
  let E : Set (CenteredPairings (OldStub m)) := {q | ¬ (Ready q ∧ OldMatesDistinct q)}
  let F : Set (CenteredPairings (OldStub m)) := {q | RestoredEdgeException q}
  have he : {q : CenteredPairings (OldStub m) | ¬ (Ready q ∧ OldMatesDistinct q ∧ ¬ RestoredEdgeException q)} =
      E ∪ F := by
    ext q
    change (¬ (Ready q ∧ OldMatesDistinct q ∧ ¬ RestoredEdgeException q)) ↔
      ¬ (Ready q ∧ OldMatesDistinct q) ∨ RestoredEdgeException q
    tauto
  have hu : uniformEventFraction (E ∪ F) ≤ uniformEventFraction E + uniformEventFraction F := by
    unfold uniformEventFraction
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le E F) (Nat.cast_nonneg _)
  have hf : uniformEventFraction F ≤ 64 / (10 * (m : ℝ) + 7) :=
    (fraction_restoredEdge_le m).trans (by
      have hd : (0 : ℝ) < 10 * (m : ℝ) + 7 := by positivity
      have hden : 0 < (10 * (m : ℝ) + 7) * (10 * (m : ℝ) + 5) * (10 * (m : ℝ) + 3) := by positivity
      apply (div_le_div_iff₀ hden hd).2
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hm, sq_nonneg (m : ℝ), pow_nonneg hm 3])
  rw [he]
  exact hu.trans ((add_le_add (fraction_bad_surgery_le m) hf).trans_eq (by rw [← add_div]; norm_num))

theorem tendsto_fraction_not_surgeryGeometry :
    Tendsto (fun m : ℕ => uniformEventFraction {q : CenteredPairings (OldStub m) |
      ¬ (Ready q ∧ OldMatesDistinct q ∧ ¬ RestoredEdgeException q)}) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => fraction_nonneg _)
    (Eventually.of_forall fraction_not_surgeryGeometry_le) (tendsto_constant_div 204)

end OpenProblems.QEDE060.SurgeryExceptional
