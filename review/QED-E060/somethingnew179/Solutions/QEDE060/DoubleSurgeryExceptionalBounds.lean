import Solutions.QEDE060.SurgeryExceptionalBounds
import Solutions.QEDE060.DoublePairingSurgery

/-!
# The local exceptions with two central pairs prescribed

The complement of the four central stubs consists of the old stubs and
sixteen active stubs. Each exceptional event specifies at most three pairs
in this uniform free pairing.
-/

namespace OpenProblems.QEDE060.DoubleSurgery

open PerfectPairing SurgeryExceptional Finset Filter
open scoped Topology

variable {n : ℕ}

abbrev Stub (n : ℕ) := Fin n × Fin 5
abbrev ActiveStub := Fin 8 × Bool
abbrev CentralStub := Fin 2 × Bool
abbrev FreeStub (n : ℕ) := Stub n ⊕ ActiveStub
abbrev AllStub (n : ℕ) := FreeStub n ⊕ CentralStub

/-- The two groups of four active pairs, in the order of the insertions. -/
def activeIndex (i : Fin 2) (a : Fin 4 × Bool) : ActiveStub := (finProdFinEquiv (i, a.1), a.2)

private def activeGroup : ActiveStub ≃ Fin 2 × (Fin 4 × Bool) :=
  ((finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).symm.prodCongr (Equiv.refl Bool)).trans
    (Equiv.prodAssoc (Fin 2) (Fin 4) Bool)

@[simp] private theorem activeGroup_activeIndex (i : Fin 2) (a : Fin 4 × Bool) :
    activeGroup (activeIndex i a) = (i, a) := by
  rcases a with ⟨j, b⟩
  let e : Fin 2 × Fin 4 ≃ Fin 8 := finProdFinEquiv
  change ((e.symm (e (i, j))).1, (e.symm (e (i, j))).2, b) = (i, j, b)
  rw [Equiv.symm_apply_apply]

theorem activeIndex_surjective (a : ActiveStub) : ∃ (i : Fin 2) (b : Fin 4 × Bool), activeIndex i b = a := by
  rcases he : activeGroup a with ⟨i, b⟩
  exact ⟨i, b, activeGroup.injective ((activeGroup_activeIndex i b).trans he.symm)⟩

private def sideEquiv (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun x := if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun x := x.elim (fun a => (0, a)) (fun a => (1, a))
  left_inv := by rintro ⟨i, a⟩; fin_cases i <;> rfl
  right_inv := by rintro (a | a) <;> rfl

private noncomputable def newStubEquiv : (ActiveStub ⊕ CentralStub) ≃ NewSurgeryStub ⊕ NewSurgeryStub :=
  ((activeGroup.sumCongr (Equiv.refl CentralStub)).trans
    (Equiv.prodSumDistrib (Fin 2) (Fin 4 × Bool) Bool).symm).trans
      (((Equiv.refl (Fin 2)).prodCongr surgeryStubEquiv).trans (sideEquiv NewSurgeryStub))

private theorem newStubEquiv_active (i : Fin 2) (a : Fin 4 × Bool) :
    newStubEquiv (Sum.inl (activeIndex i a)) =
      if i = 0 then Sum.inl (surgeryLinkStub a) else Sum.inr (surgeryLinkStub a) := by
  simp [newStubEquiv, sideEquiv]

/-- The actual labels used by the configuration model after both insertions. -/
noncomputable def appendDoubleStubEquiv (n : ℕ) : AllStub n ≃ Stub (n + 2 + 2) :=
  (Equiv.sumAssoc (Stub n) ActiveStub CentralStub).trans
    (((Equiv.refl (Stub n)).sumCongr newStubEquiv).trans
      ((Equiv.sumAssoc (Stub n) NewSurgeryStub NewSurgeryStub).symm.trans
        (((appendSurgeryStubEquiv n).sumCongr (Equiv.refl NewSurgeryStub)).trans
          (appendSurgeryStubEquiv (n + 2)))))

@[simp] theorem appendDoubleStubEquiv_old (n : ℕ) (x : Stub n) :
    appendDoubleStubEquiv n (Sum.inl (Sum.inl x)) =
      appendSurgeryStubEquiv (n + 2) (Sum.inl (appendSurgeryStubEquiv n (Sum.inl x))) := rfl

@[simp] theorem appendDoubleStubEquiv_first_active (n : ℕ) (a : Fin 4 × Bool) :
    appendDoubleStubEquiv n (Sum.inl (Sum.inr (activeIndex 0 a))) =
      appendSurgeryStubEquiv (n + 2) (Sum.inl (appendSurgeryStubEquiv n (Sum.inr (surgeryLinkStub a)))) := by
  simp [appendDoubleStubEquiv, newStubEquiv_active]

@[simp] theorem appendDoubleStubEquiv_second_active (n : ℕ) (a : Fin 4 × Bool) :
    appendDoubleStubEquiv n (Sum.inl (Sum.inr (activeIndex 1 a))) =
      appendSurgeryStubEquiv (n + 2) (Sum.inr (surgeryLinkStub a)) := by
  simp [appendDoubleStubEquiv, newStubEquiv_active]

/-- The four fixed stubs, in order, at the end of the enlarged vertex set. -/
theorem appendDoubleStubEquiv_central (n : ℕ) (i : Fin 2) (b : Bool) :
    appendDoubleStubEquiv n (Sum.inr (i, b)) =
      (⟨n + 2 * i.val + b.toNat, by cases b <;> simp [Bool.toNat] <;> omega⟩, 4) := by
  fin_cases i <;> cases b <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [appendDoubleStubEquiv, newStubEquiv, sideEquiv, Bool.toNat]

/-- The two prescribed central pairs in the enlarged half-edge type. -/
abbrev CenteredPairings (n : ℕ) :=
  {q : PerfectPairing (AllStub n) // ∀ i : Fin 2, q.val (Sum.inr (i, false)) = Sum.inr (i, true)}

/-- The same central edges in the usual `Pairing` model. -/
abbrev CenteredConfigurations (n : ℕ) :=
  {q : Pairing (n + 2 + 2) // ∀ i : Fin 2,
    q.partner (appendDoubleStubEquiv n (Sum.inr (i, false))) =
      appendDoubleStubEquiv n (Sum.inr (i, true))}

private noncomputable def doubleConfiguration (n : ℕ) : PerfectPairing (AllStub n) ≃ Pairing (n + 2 + 2) :=
  (relabelEquiv (appendDoubleStubEquiv n)).trans (Pairing.equivPerfect (n + 2 + 2)).symm

private theorem doubleConfiguration_partner (n : ℕ) (q : PerfectPairing (AllStub n)) (x : AllStub n) :
    (doubleConfiguration n q).partner (appendDoubleStubEquiv n x) =
      appendDoubleStubEquiv n (q.val x) := by
  change ((relabelEquiv (appendDoubleStubEquiv n)) q).val (appendDoubleStubEquiv n x) = _
  simp

noncomputable def centeredConfigurationEquiv (n : ℕ) : CenteredPairings n ≃ CenteredConfigurations n :=
  (doubleConfiguration n).subtypeEquiv (fun _ => by simp only [doubleConfiguration_partner, Equiv.apply_eq_iff_eq])

@[simp] theorem centeredConfiguration_partner (q : CenteredPairings n) (x : AllStub n) :
    (centeredConfigurationEquiv n q).val.partner (appendDoubleStubEquiv n x) =
      appendDoubleStubEquiv n (q.val.val x) := doubleConfiguration_partner n q.val x

private def centralEmbedding (n : ℕ) : Fin 2 × Bool ↪ AllStub n := Function.Embedding.inr

private noncomputable def freeToComplement (n : ℕ) :
    FreeStub n ≃ ((Set.range (centralEmbedding n))ᶜ : Set (AllStub n)) :=
  Equiv.ofBijective (fun x => ⟨Sum.inl x, by rintro ⟨a, h⟩; exact Sum.inr_ne_inl h⟩) (by
    constructor
    · intro a b h
      exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      cases x with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact False.elim (hx ⟨b, rfl⟩))

/-- Remove the two prescribed pairs, leaving a uniform free pairing. -/
noncomputable def centeredFreeEquiv (n : ℕ) : CenteredPairings n ≃ PerfectPairing (FreeStub n) :=
  ((Equiv.subtypeEquivRight (prescribed_iff (centralEmbedding n))).symm.trans
    (completionsEquiv (prescribed (centralEmbedding n)))).trans
      (relabelEquiv (freeToComplement n).symm)

/-- Removing the central pairs leaves every free half-edge partner unchanged. -/
theorem centeredFreeEquiv_partner (q : CenteredPairings n) (a : FreeStub n) :
    Sum.inl ((centeredFreeEquiv n q).val a) = q.val.val (Sum.inl a) := by
  let e := freeToComplement n
  let p := (Equiv.subtypeEquivRight (prescribed_iff (centralEmbedding n))).symm q
  change (e ((relabelEquiv e.symm (completionsEquiv (prescribed (centralEmbedding n)) p)).val a)).val = _
  rw [relabelEquiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-- All sixteen active stubs have old partners. -/
def Ready (p : PerfectPairing (FreeStub n)) : Prop :=
  ∀ a : ActiveStub, ∃ x : Stub n, p.val (Sum.inr a) = Sum.inl x

/-- The active stubs have pairwise distinct old partner vertices. -/
def DistinctMates (p : PerfectPairing (FreeStub n)) : Prop :=
  ∀ a b : ActiveStub, a ≠ b → ∀ u i j, ¬ (p.val (Sum.inr a) = Sum.inl ((u : Fin n), i) ∧
    p.val (Sum.inr b) = Sum.inl (u, j))

/-- The local conditions that allow recovery of both insertions without graph defects. -/
def Geometry (q : CenteredPairings n) : Prop :=
  let p := centeredFreeEquiv n q
  Ready p ∧ DistinctMates p ∧ ∀ k : TriangleIndex n 8, p ∉ triangleEvent k

private abbrev ActivePair := {a : ActiveStub × ActiveStub // a.1 ≠ a.2}
private abbrev Collision (n : ℕ) := ActivePair × Fin n × SlotPairs
private abbrev Exception (n : ℕ) := (ActivePair ⊕ Collision n) ⊕ TriangleIndex n 8

private def failureEvent (e : Exception n) : Set (PerfectPairing (FreeStub n)) :=
  match e with
  | .inl (.inl k) => {p | p.val (Sum.inr k.val.1) = Sum.inr k.val.2}
  | .inl (.inr k) => {p | p.val (Sum.inr k.1.val.1) = Sum.inl (k.2.1, k.2.2.val.1) ∧
    p.val (Sum.inr k.1.val.2) = Sum.inl (k.2.1, k.2.2.val.2)}
  | .inr k => triangleEvent k

set_option maxRecDepth 8192 in
private theorem card_activePair : Fintype.card ActivePair = 240 := by decide +kernel

private theorem card_collision (m : ℕ) : Fintype.card (Collision (2 * m)) = 9600 * m := by
  simp only [Collision, Fintype.card_prod, Fintype.card_fin, card_activePair, card_slotPairs]
  ring

private theorem card_triangle (m : ℕ) : Fintype.card (TriangleIndex (2 * m) 8) ≤ 12800 * m^2 := by
  have h := Fintype.card_le_of_injective _
    (Subtype.val_injective (p := fun uv : Fin (2 * m) × Fin (2 * m) => uv.1 ≠ uv.2))
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  simp only [TriangleIndex, Fintype.card_prod, Fintype.card_fin, card_slotPairs]
  calc
    _ ≤ 8 * ((2 * m) * (2 * m) * (20 * 20)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ h)
    _ = _ := by ring

private theorem card_free (m r k : ℕ) (h : k + r = 5 * m + 8) :
    Fintype.card (FreeStub (2 * m)) = 2 * (k + r) := by
  rw [h]
  simp only [FreeStub, Stub, ActiveStub, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

private theorem fraction_activeEvent (m : ℕ) (a : ActivePair) :
    uniformEventFraction (failureEvent (n := 2 * m) (.inl (.inl a))) = (10 * (m : ℝ) + 15)⁻¹ := by
  unfold failureEvent
  rw [fraction_pair (card_free m 1 (5*m + 7) (by omega)) (fun h => a.property (Sum.inr_injective h))]
  push_cast
  congr 1
  ring

private theorem fraction_collisionEvent (m : ℕ) (a : Collision (2 * m)) :
    uniformEventFraction (failureEvent (.inl (.inr a))) =
      ((10 * (m : ℝ) + 15) * (10 * (m : ℝ) + 13))⁻¹ := by
  unfold failureEvent
  rw [fraction_two_links (card_free m 2 (5*m + 6) (by omega)) a.1.property
    (fun h => a.2.2.property (congrArg Prod.snd h))]
  push_cast
  congr 1
  ring

private theorem fraction_triangleEvent (m : ℕ) (a : TriangleIndex (2 * m) 8) :
    uniformEventFraction (failureEvent (.inr a)) =
      ((10 * (m : ℝ) + 15) * (10 * (m : ℝ) + 13) * (10 * (m : ℝ) + 11))⁻¹ := by
  rw [uniformEventFraction, ← Nat.card_coe_set_eq]
  change (Nat.card {p : PerfectPairing (FreeStub (2 * m)) //
    ∀ j, p.val (triangleEmbedding a (j, false)) = triangleEmbedding a (j, true)} : ℝ) / _ = _
  rw [prescribed_fraction (triangleEmbedding a) (card_free m 3 (5*m + 5) (by omega))]
  simp only [prod_range_succ, prod_range_zero, one_mul, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero]
  push_cast
  congr 1
  ring

private theorem notGeometry_subset (n : ℕ) : {q : CenteredPairings n | ¬ Geometry q} ⊆
    centeredFreeEquiv n ⁻¹' (⋃ e, failureEvent e) := by
  intro q hq
  change ¬ (Ready (centeredFreeEquiv n q) ∧ DistinctMates (centeredFreeEquiv n q) ∧
    ∀ k : TriangleIndex n 8, centeredFreeEquiv n q ∉ triangleEvent k) at hq
  let p := centeredFreeEquiv n q
  change p ∈ ⋃ e, failureEvent e
  by_cases hr : Ready p
  · by_cases hd : DistinctMates p
    · have h : ¬ ∀ k : TriangleIndex n 8, p ∉ triangleEvent k := fun he => hq ⟨hr, hd, he⟩
      push Not at h
      obtain ⟨k, hk⟩ := h
      exact Set.mem_iUnion.2 ⟨.inr k, hk⟩
    · unfold DistinctMates at hd
      push Not at hd
      obtain ⟨a, b, hab, u, i, j, ha, hb⟩ := hd
      have hij : i ≠ j := by
        intro h
        subst j
        exact hab (Sum.inr_injective (p.val.injective (ha.trans hb.symm)))
      exact Set.mem_iUnion.2 ⟨.inl (.inr (⟨(a, b), hab⟩, u, ⟨(i, j), hij⟩)), ha, hb⟩
  · unfold Ready at hr
    push Not at hr
    obtain ⟨a, ha⟩ := hr
    cases h : p.val (Sum.inr a) with
    | inl x => exact False.elim (ha x h)
    | inr b =>
      have hn : a ≠ b := fun he => p.property.2 _ (he ▸ h)
      exact Set.mem_iUnion.2 ⟨.inl (.inl ⟨(a, b), hn⟩), h⟩

/-- The conditional double-surgery exception probability is (O(1/m)). -/
theorem fraction_not_geometry_le (m : ℕ) :
    uniformEventFraction {q : CenteredPairings (2 * m) | ¬ Geometry q} ≤ 1328 / (10 * (m : ℝ) + 15) := by
  classical
  let d : ℝ := 10 * (m : ℝ) + 15
  let e : ℝ := 10 * (m : ℝ) + 13
  let f : ℝ := 10 * (m : ℝ) + 11
  have hnum : (Fintype.card (TriangleIndex (2 * m) 8) : ℝ) ≤ 12800 * (m : ℝ)^2 := by
    exact_mod_cast card_triangle m
  have hdef : 0 < d * e * f := by dsimp [d, e, f]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hineq₁ : 9600 * (m : ℝ) / (d * e) ≤ 960 / d := by
    rw [mul_comm d e, ← div_div]
    apply div_le_div_of_nonneg_right _ hd.le
    apply (div_le_iff₀ (by dsimp [e]; positivity)).2
    dsimp [e]
    linarith
  have hineq₂ : 12800 * (m : ℝ)^2 / (d * e * f) ≤ 128 / d := by
    rw [show d * e * f = (e * f) * d by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ hd.le
    apply (div_le_iff₀ (by dsimp [e, f]; positivity)).2
    dsimp [e, f]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith only [hm]
  calc
    _ ≤ uniformEventFraction (centeredFreeEquiv (2 * m) ⁻¹' (⋃ a, failureEvent a)) :=
      fraction_mono (notGeometry_subset (2 * m))
    _ = uniformEventFraction (⋃ a : Exception (2 * m), failureEvent a) := fraction_equiv _ _
    _ ≤ ∑ a : Exception (2 * m), uniformEventFraction (failureEvent a) := fraction_iUnion_le _
    _ = 240 / d + 9600 * (m : ℝ) / (d * e) + (Fintype.card (TriangleIndex (2 * m) 8) : ℝ) / (d * e * f) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [fraction_activeEvent, fraction_collisionEvent, fraction_triangleEvent, sum_const, card_univ,
        card_activePair, card_collision, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, d, e, f]
    _ ≤ 240 / d + 960 / d + 128 / d := by
      apply add_le_add (add_le_add le_rfl hineq₁)
      exact (div_le_div_of_nonneg_right hnum hdef.le).trans hineq₂
    _ = _ := by rw [← add_div, ← add_div]; norm_num [d]

/-- The local exceptions vanish when sampling with both central pairs prescribed. -/
theorem tendsto_fraction_not_geometry :
    Tendsto (fun m : ℕ => uniformEventFraction {q : CenteredPairings (2 * m) | ¬ Geometry q})
      atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 10 * (m : ℝ) + 15) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hd : Tendsto (fun m : ℕ => 1328 / (10 * (m : ℝ) + 15)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h)
  exact squeeze_zero' (Eventually.of_forall fun _ => fraction_nonneg _)
    (Eventually.of_forall fraction_not_geometry_le) hd

end OpenProblems.QEDE060.DoubleSurgery
