import Solutions.QEDE060.MarkedBucketPairings
import Solutions.QEDE060.MarkedRainbowChoices
import Solutions.QEDE060.RainbowPairingCount

/-!
# Fixed-colour rainbow pairings extending prescribed edges

Each used slot has a forced direction, determined by the colour of
its prescribed mate. Per-vertex polynomials count compatible slot
assignments. The remaining pairing in each bucket is then arbitrary.
-/

namespace OpenProblems.QEDE060.Rainbow

open Polynomial
open scoped Nat

variable {m : ℕ} {s : Set (HalfEdge m)}

private abbrev nextColour : Equiv.Perm (Fin 3) := finRotate 3

private theorem nextColour_not_prev : ∀ c : Fin 3, nextColour.symm c ≠ nextColour c := by decide

private theorem other_is_next_or_prev : ∀ c d : Fin 3, d ≠ c →
    d = nextColour c ∨ d = nextColour.symm c := by decide

/-- Each prescribed pair joins vertices of distinct colours. -/
def ProperPrescribed (p : PerfectPairing s) : Prop :=
  ∀ x : s, (p.val x).val.1 ≠ x.val.1

/-- A used slot is marked exactly when its prescribed mate has the next colour. -/
def requiredTag (p : PerfectPairing s) (x : s) : Fin 3 ⊕ Fin 3 :=
  if (p.val x).val.1 = nextColour x.val.1 then .inl x.val.1 else .inr (nextColour.symm x.val.1)

theorem requiredTag_swaps (p : PerfectPairing s) (hp : ProperPrescribed p) (x : s) :
    requiredTag p (p.val x) = (requiredTag p x).swap := by
  let y := p.val x
  have hyx : p.val y = x := p.involutive x
  change (if (p.val y).val.1 = nextColour y.val.1 then Sum.inl y.val.1 else Sum.inr (nextColour.symm y.val.1)) =
    (if y.val.1 = nextColour x.val.1 then Sum.inl x.val.1 else Sum.inr (nextColour.symm x.val.1)).swap
  rcases other_is_next_or_prev x.val.1 y.val.1 (hp x) with hf | hb
  · have hprev : nextColour.symm y.val.1 = x.val.1 := by rw [hf,Equiv.symm_apply_apply]
    have hy : (p.val y).val.1 ≠ nextColour y.val.1 := by
      rw [hyx,← hprev]
      exact nextColour_not_prev _
    rw [if_neg hy,if_pos hf,Sum.swap_inl,hprev]
  · have hx : y.val.1 ≠ nextColour x.val.1 := by rw [hb]; exact nextColour_not_prev _
    have hy : (p.val y).val.1 = nextColour y.val.1 := by rw [hyx,hb,Equiv.apply_symm_apply]
    rw [if_pos hy,if_neg hx,Sum.swap_inr,hb]

/-- At each vertex, the slots with prescribed forward mates. -/
noncomputable def forcedIn (p : PerfectPairing s) (c : Fin 3) (v : Fin (2*m)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ h : (c,v,i) ∈ s, requiredTag p ⟨(c,v,i),h⟩ = .inl c

/-- At each vertex, the slots with prescribed backward mates. -/
noncomputable def forcedOut (p : PerfectPairing s) (c : Fin 3) (v : Fin (2*m)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ h : (c,v,i) ∈ s, requiredTag p ⟨(c,v,i),h⟩ = .inr (nextColour.symm c)

theorem mem_forcedIn (p : PerfectPairing s) (c : Fin 3) (v : Fin (2*m)) (i : Fin 5) :
    i ∈ forcedIn p c v ↔ ∃ h : (c,v,i) ∈ s, requiredTag p ⟨(c,v,i),h⟩ = .inl c := by
  simp [forcedIn]

theorem mem_forcedOut (p : PerfectPairing s) (c : Fin 3) (v : Fin (2*m)) (i : Fin 5) :
    i ∈ forcedOut p c v ↔ ∃ h : (c,v,i) ∈ s, requiredTag p ⟨(c,v,i),h⟩ = .inr (nextColour.symm c) := by
  simp [forcedOut]

theorem forcedIn_disjoint_forcedOut (p : PerfectPairing s) (c : Fin 3) (v : Fin (2*m)) :
    Disjoint (forcedIn p c v) (forcedOut p c v) := by
  refine Finset.disjoint_left.mpr fun i hi ho => ?_
  obtain ⟨_,hleft⟩ := (mem_forcedIn p c v i).mp hi
  obtain ⟨_,hright⟩ := (mem_forcedOut p c v i).mp ho
  exact Sum.inl_ne_inr (hleft.symm.trans hright)

theorem tag_agrees_iff_forced (p : PerfectPairing s) (a : Choices m) :
    (∀ x : s, tag a x.val = requiredTag p x) ↔
      ∀ c v, (a c v).val ∈ forcedChoices (forcedIn p c v) (forcedOut p c v) := by
  constructor
  · intro h c v
    refine Finset.mem_filter.mpr ⟨(a c v).property, ?_, ?_⟩
    · intro i hi
      obtain ⟨hx,he⟩ := (mem_forcedIn p c v i).mp hi
      have ht : tag a (c,v,i) = .inl c := (h ⟨(c,v,i),hx⟩).trans he
      by_contra hn
      simp [tag,hn] at ht
    · refine Finset.disjoint_left.mpr fun i hi ho => ?_
      obtain ⟨hx,he⟩ := (mem_forcedOut p c v i).mp ho
      have ht : tag a (c,v,i) = .inr (nextColour.symm c) := (h ⟨(c,v,i),hx⟩).trans he
      simp [tag,hi] at ht
  · intro h x
    rcases x with ⟨⟨c,v,i⟩,hx⟩
    have hforced := (Finset.mem_filter.mp (h c v)).2
    let x : s := ⟨(c,v,i),hx⟩
    change tag a (c,v,i) = requiredTag p x
    by_cases hNext : (p.val x).val.1 = nextColour c
    · have hreq : requiredTag p x = .inl c := by
        unfold requiredTag
        exact if_pos hNext
      have hslot := hforced.1 ((mem_forcedIn p c v i).mpr ⟨hx,hreq⟩)
      simp [tag,hslot,hreq]
    · have hreq : requiredTag p x = .inr (nextColour.symm c) := by
        unfold requiredTag
        exact if_neg hNext
      have hslot : i ∉ (a c v).val := fun hi =>
        Finset.disjoint_left.mp hforced.2 hi ((mem_forcedOut p c v i).mpr ⟨hx,hreq⟩)
      simp [tag,hslot,hreq]

theorem tags_on_prescribed_iff_agree (p : PerfectPairing s) (hp : ProperPrescribed p) (a : Choices m) :
    (∀ x : s, tag a (p.val x).val = (tag a x.val).swap) ↔ (∀ x : s, tag a x.val = requiredTag p x) := by
  constructor
  · intro h x
    have he := mem_choices_iff_next_of_tag_swap x.val (p.val x).val (h x)
    unfold tag requiredTag
    change (if x.val.2.2 ∈ (a x.val.1 x.val.2.1).val then Sum.inl x.val.1
      else Sum.inr (nextColour.symm x.val.1)) =
      (if (p.val x).val.1 = nextColour x.val.1 then Sum.inl x.val.1 else Sum.inr (nextColour.symm x.val.1))
    simp only [he]
  · intro h x
    rw [h (p.val x), h x, requiredTag_swaps p hp]

/-- The forced slot assignments in one balanced colour class. -/
abbrev ForcedClass (p : PerfectPairing s) (c : Fin 3) :=
  {a : ∀ v : Fin (2*m), ↥(forcedChoices (forcedIn p c v) (forcedOut p c v)) //
    ∑ v, (a v).val.card = 5*m}

private abbrev ForcedAssignment (p : PerfectPairing s) := ∀ c, ForcedClass p c

private def forgetForced {p : PerfectPairing s} (a : ForcedAssignment p) : BalancedAssignment m :=
  fun c => ⟨fun v => ⟨((a c).val v).val, (Finset.mem_filter.mp ((a c).val v).property).1⟩,
    (a c).property⟩

private def addForced (p : PerfectPairing s) (a : BalancedAssignment m)
    (h : ∀ c v, ((a c).val v).val ∈ forcedChoices (forcedIn p c v) (forcedOut p c v)) :
    ForcedAssignment p := fun c => ⟨fun v => ⟨((a c).val v).val,h c v⟩,(a c).property⟩

private theorem forgetForced_agrees {p : PerfectPairing s} (a : ForcedAssignment p) :
    ∀ x : s, tag (fun c => (forgetForced a c).val) x.val = requiredTag p x :=
  (tag_agrees_iff_forced p _).mpr (fun c v => ((a c).val v).property)

/-- The number of used pairs in this opposite-tag bucket. -/
noncomputable def usedBucket (p : PerfectPairing s) (c : Fin 3) : ℕ :=
  Nat.card (PerfectPairing.Bucket (requiredTag p) (.inl c))

private theorem required_inl_spec (p : PerfectPairing s) {x : s} {c : Fin 3}
    (h : requiredTag p x = .inl c) : x.val.1 = c ∧ x.val.2.2 ∈ forcedIn p c x.val.2.1 := by
  rcases x with ⟨⟨j,v,b⟩,hx⟩
  let x : s := ⟨(j,v,b),hx⟩
  change requiredTag p x = .inl c at h
  by_cases hn : (p.val x).val.1 = nextColour j
  · have hj : j = c := by
      have he : requiredTag p x = .inl j := if_pos hn
      exact Sum.inl.inj (he.symm.trans h)
    subst c
    exact ⟨rfl,(mem_forcedIn p j v b).mpr ⟨hx,h⟩⟩
  · have he : requiredTag p x = .inr (nextColour.symm j) := if_neg hn
    cases he.symm.trans h

private noncomputable def usedBucketEquiv (p : PerfectPairing s) (c : Fin 3) :
    PerfectPairing.Bucket (requiredTag p) (.inl c) ≃
      (Σ v : Fin (2*m), ↥(forcedIn p c v)) where
  toFun x := ⟨x.val.val.2.1, ⟨x.val.val.2.2,(required_inl_spec p x.property).2⟩⟩
  invFun x := by
    let h := (mem_forcedIn p c x.1 x.2.val).mp x.2.property
    exact ⟨⟨(c,x.1,x.2.val),h.choose⟩,h.choose_spec⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (required_inl_spec p x.property).1.symm rfl
  right_inv _ := rfl

theorem usedBucket_eq_sum_forcedIn (p : PerfectPairing s) (c : Fin 3) :
    usedBucket p c = ∑ v, (forcedIn p c v).card := by
  classical
  rw [usedBucket,Nat.card_congr (usedBucketEquiv p c),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp

/-- Every prescribed edge occupies exactly one used left bucket slot. -/
theorem twice_sum_usedBucket (p : PerfectPairing s) (hp : ProperPrescribed p) :
    2 * (∑ c, usedBucket p c) = Nat.card s := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (requiredTag p)).symm
  rw [Nat.card_sigma,Fintype.sum_sum_type] at h
  have he (c : Fin 3) :
      Nat.card (PerfectPairing.Bucket (requiredTag p) (.inr c)) = usedBucket p c :=
    (Nat.card_congr (PerfectPairing.taggedEquivBucketBijections (requiredTag p)
      ⟨p,requiredTag_swaps p hp⟩ c)).symm
  simp_rw [he] at h
  change Nat.card s = (∑ c, usedBucket p c) + ∑ c, usedBucket p c at h
  omega

private theorem fixedForcedAssignment_count (p : PerfectPairing s) (hp : ProperPrescribed p)
    (a : ForcedAssignment p) :
    Nat.card (PerfectPairing.TaggedCompletions (tag fun c => (forgetForced a c).val) p) =
      ∏ c, (5*m - usedBucket p c)! := by
  let a' : Choices m := fun c => (forgetForced a c).val
  have ha : ∀ c, weight a' c = 5*m := fun c => (forgetForced a c).property
  have hl (c : Fin 3) : Nat.card (PerfectPairing.Bucket (tag a') (.inl c)) = 5*m := by
    rw [ncard_leftBucket,ha]
  have hr (c : Fin 3) : Nat.card (PerfectPairing.Bucket (tag a') (.inr c)) = 5*m := by
    have h := ncard_rightBucket a' c
    change Nat.card (PerfectPairing.Bucket (tag a') (.inr c)) + weight a' (nextColour c) = 10*m at h
    rw [ha] at h
    omega
  have htag := (tags_on_prescribed_iff_agree p hp a').mpr (forgetForced_agrees a)
  have h := PerfectPairing.card_taggedCompletions_eq_prod_factorial (tag a') p (fun _ => 5*m) htag hl hr
  have he : (fun x : s => tag a' x.val) = requiredTag p := funext (forgetForced_agrees a)
  rw [he] at h
  exact h

/-- The locally rainbow pairings extending the prescribed edges. -/
abbrev PrescribedRainbow (p : PerfectPairing s) :=
  {q : PerfectPairing (HalfEdge m) // LocallyRainbow q ∧ ∀ x : s, q.val x = (p.val x).val}

private def forcedSigmaEquiv (p : PerfectPairing s) (hp : ProperPrescribed p) :
    (Σ a : ForcedAssignment p, PerfectPairing.TaggedCompletions (tag fun c => (forgetForced a c).val) p) ≃
      {z : Σ a : BalancedAssignment m, PerfectPairing.Tagged (tag fun c => (a c).val) //
        ∀ x : s, z.2.val.val x = (p.val x).val} where
  toFun z := ⟨⟨forgetForced z.1,z.2.val⟩,z.2.property⟩
  invFun z := by
    let a' : Choices m := fun c => (z.val.1 c).val
    have htag (x : s) : tag a' (p.val x).val = (tag a' x.val).swap := by
      rw [← z.property x]
      exact z.val.2.property x.val
    have hforced := (tag_agrees_iff_forced p a').mp ((tags_on_prescribed_iff_agree p hp a').mp htag)
    exact ⟨addForced p z.val.1 hforced,⟨z.val.2,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def prescribedRainbowEquiv (p : PerfectPairing s) (hp : ProperPrescribed p) :
    (Σ a : ForcedAssignment p, PerfectPairing.TaggedCompletions (tag fun c => (forgetForced a c).val) p) ≃
      PrescribedRainbow p := by
  let e : {z : Σ a : BalancedAssignment m, PerfectPairing.Tagged (tag fun c => (a c).val) //
      ∀ x : s, z.2.val.val x = (p.val x).val} ≃
      {q : CompatiblePairing m // ∀ x : s, q.val.val x = (p.val x).val} :=
    (assignmentEquiv m).subtypeEquiv (fun _ => Iff.rfl)
  let finish : {q : CompatiblePairing m // ∀ x : s, q.val.val x = (p.val x).val} ≃ PrescribedRainbow p :=
    ⟨fun q => ⟨q.val.val,(locallyRainbow_iff q.val.val).mpr q.val.property,q.property⟩,
      fun q => ⟨⟨q.val,(locallyRainbow_iff q.val).mp q.property.1⟩,q.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (forcedSigmaEquiv p hp).trans (e.trans finish)

/-- Exact fixed-colouring count for any proper prescribed partial pairing. -/
theorem card_prescribedRainbow (p : PerfectPairing s) (hp : ProperPrescribed p) :
    Nat.card (PrescribedRainbow p) =
      (∏ c, Nat.card (ForcedClass p c)) * ∏ c, (5*m - usedBucket p c)! := by
  classical
  rw [← Nat.card_congr (prescribedRainbowEquiv p hp),Nat.card_sigma]
  simp_rw [fixedForcedAssignment_count p hp]
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_pi]

/-- The forced assignment count in one class is its marked generating coefficient. -/
theorem card_forcedClass_coefficient (p : PerfectPairing s) (c : Fin 3) :
    (Nat.card (ForcedClass p c) : ℤ) =
      (∏ v, forcedPolynomial (forcedIn p c v) (forcedOut p c v)).coeff (5*m) := by
  have h := coeff_forcedPolynomial_prod (forcedIn p c) (forcedOut p c) (5*m)
  rw [← Nat.card_coe_set_eq] at h
  exact h.symm

/-- The coefficient and factorial formula for prescribed marked pairs. -/
theorem card_prescribedRainbow_coefficient (p : PerfectPairing s) (hp : ProperPrescribed p) :
    (Nat.card (PrescribedRainbow p) : ℤ) =
      (∏ c, (∏ v, forcedPolynomial (forcedIn p c v) (forcedOut p c v)).coeff (5*m)) *
        ∏ c, ((5*m - usedBucket p c)! : ℤ) := by
  rw [card_prescribedRainbow p hp,Nat.cast_mul]
  simp_rw [Nat.cast_prod,card_forcedClass_coefficient]

/-- Separate the ordinary factors from the finitely many placed vertices of a class. -/
theorem prod_forcedPolynomial_of_cover {α : Type*} [Fintype α] (p : PerfectPairing s) (c : Fin 3)
    (e : α ↪ Fin (2*m))
    (hCover : ∀ x : s, x.val.1 = c → x.val.2.1 ∈ Set.range e) :
    (∏ v, forcedPolynomial (forcedIn p c v) (forcedOut p c v)) =
      rainbowVertexPolynomial ^ (2*m - Fintype.card α) *
        ∏ j, forcedPolynomial (forcedIn p c (e j)) (forcedOut p c (e j)) := by
  classical
  let t := (Finset.univ : Finset α).map e
  let f (v : Fin (2*m)) := forcedPolynomial (forcedIn p c v) (forcedOut p c v)
  have h (v : Fin (2*m)) (hv : v ∈ Finset.univ \ t) : f v = rainbowVertexPolynomial := by
    have hn : v ∉ Set.range e := fun ⟨i,hi⟩ =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
    have hIn : forcedIn p c v = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hx,_⟩ := (mem_forcedIn p c v i).mp hi
      exact hn (hCover ⟨(c,v,i),hx⟩ rfl)
    have hOut : forcedOut p c v = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hx,_⟩ := (mem_forcedOut p c v i).mp hi
      exact hn (hCover ⟨(c,v,i),hx⟩ rfl)
    simp [f,hIn,hOut]
  change (∏ v, f v) = _
  rw [← Finset.prod_sdiff (Finset.subset_univ t)]
  have hOrd : (∏ v ∈ Finset.univ \ t, f v) = rainbowVertexPolynomial^(2*m - Fintype.card α) := by
    rw [Finset.prod_congr rfl h,Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ t)]
    simp [t]
  rw [hOrd]
  dsimp only [t]
  rw [Finset.prod_map]

end OpenProblems.QEDE060.Rainbow
