import Solutions.QEDE060.PairingSurgeryGraph
import Solutions.QEDE060.SurgeryExceptionalBounds

/-!
# Transfer from conditioned pairings to ordered marked pairings

The three local exceptions are the only obstacles to the inverse surgery on
simple pairings. Their conditional probability vanishes independently of
the marked colouring estimate.
-/

namespace OpenProblems.QEDE060.SurgeryExceptional

open PerfectPairing

variable {n : ℕ}

/-- The configuration model with the two inserted central stubs prescribed. -/
abbrev CenteredConfigurations (n : ℕ) :=
  {q : Pairing (n + 2) //
    q.partner (appendSurgeryStubEquiv n (Sum.inr (0, 4))) =
      appendSurgeryStubEquiv n (Sum.inr (1, 4))}

/-- Convert the abstract enlarged half-edge type to the configuration's indexing. -/
def centeredConfigurationEquiv (n : ℕ) :
    CenteredPairings (Fin n × Fin 5) ≃ CenteredConfigurations n :=
  (surgeryConfiguration n).subtypeEquiv fun p => by
    rw [surgeryConfiguration_partner, Equiv.apply_eq_iff_eq]

@[simp]
theorem centeredConfiguration_partner (q : CenteredPairings (Fin n × Fin 5))
    (x : (Fin n × Fin 5) ⊕ NewSurgeryStub) :
    (centeredConfigurationEquiv n q).val.partner (appendSurgeryStubEquiv n x) =
      appendSurgeryStubEquiv n (q.val.val x) := surgeryConfiguration_partner n q.val x

/-- Ready pairings in the exact labelled model. -/
def readyConfiguration (q : CenteredPairings (Fin n × Fin 5)) (h : Ready q) :
    ReadyConfigurations n := by
  refine ⟨(centeredConfigurationEquiv n q).val, (centeredConfigurationEquiv n q).property, fun a => ?_⟩
  obtain ⟨x, hx⟩ := h a
  exact ⟨x, (centeredConfiguration_partner q _).trans (congrArg (appendSurgeryStubEquiv n) hx)⟩

/-- Absence of the three local exceptions guarantees a valid inverse surgery
for every simple graph realized by the enlarged pairing. -/
theorem goodInverseSurgery_of_geometry (q : CenteredPairings (Fin n × Fin 5)) (h : Ready q)
    (hd : OldMatesDistinct q) (ht : ¬ RestoredEdgeException q)
    {H : SimpleGraph (Fin (n + 2))} (hH : (centeredConfigurationEquiv n q).val.Realizes H) :
    GoodInverseSurgery (readyConfiguration q h) := by
  let r := readyConfiguration q h
  let s := (surgeryReadyConfigurationEquiv n).symm r
  let e := s.1
  have he : (markedSurgeryConfigurationEquiv e s.2).val = (centeredConfigurationEquiv n q).val := by
    change (markedSurgeryConfigurationEquiv s.1 s.2).val = r.val
    rw [← surgeryReadyConfigurationEquiv_apply]
    exact congrArg Subtype.val ((surgeryReadyConfigurationEquiv n).apply_symm_apply r)
  have hLink (a : ActiveStub) : q.val.val (Sum.inl (e a)) = Sum.inr (surgeryLinkStub a) := by
    apply (appendSurgeryStubEquiv n).injective
    exact (centeredConfiguration_partner q _).symm.trans
      (congrArg (fun p : Pairing (n + 2) => p.partner (appendSurgeryStubEquiv n (Sum.inl (e a))))
        he.symm |>.trans ((markedSurgeryConfigurationEquiv e s.2).property.1 a))
  have hMate (a : ActiveStub) : q.val.val (Sum.inr (surgeryLinkStub a)) = Sum.inl (e a) :=
    (congrArg q.val.val (hLink a)).symm.trans (q.val.involutive _)
  change (configurationMarks e).Disjoint ∧ ∃ H, r.val.Realizes H ∧ RestoredEdgesAbsent e H
  refine ⟨configurationMarks_disjoint_iff.mpr ?_, H, hH, ?_⟩
  · intro a b hab
    by_contra hn
    have hb : (e b).1 = (e a).1 := hab.symm
    exact hd a b hn (e a).1 (e a).2 (e b).2 ⟨hMate a, (hMate b).trans (congrArg Sum.inl (Prod.ext hb rfl))⟩
  · intro j hadj
    let a := e (j, false)
    let b := e (j, true)
    have hne : a.1 ≠ b.1 := by
      intro heq
      exact hd (j, false) (j, true) (by simp) a.1 a.2 b.2
        ⟨hMate _, (hMate (j, true)).trans (by change Sum.inl b = Sum.inl (a.1, b.2); rw [heq])⟩
    obtain ⟨i, hi⟩ := (hH.bijective (Fin.castAdd 2 a.1)).surjective ⟨Fin.castAdd 2 b.1, hadj⟩
    let p := (centeredConfigurationEquiv n q).val
    let k := (p.partner (Fin.castAdd 2 a.1, i)).2
    have hEdge : q.val.val (Sum.inl (a.1, i)) = Sum.inl (b.1, k) := by
      apply (appendSurgeryStubEquiv n).injective
      rw [← centeredConfiguration_partner q]
      apply Prod.ext
      · exact congrArg Subtype.val hi
      · rfl
    have hEdge' : q.val.val (Sum.inl (b.1, k)) = Sum.inl (a.1, i) :=
      (congrArg q.val.val hEdge).symm.trans (q.val.involutive _)
    have hi' : a.2 ≠ i := by
      intro ha
      have heq : a = (a.1, i) := Prod.ext rfl ha
      exact Sum.inl_ne_inr (hEdge.symm.trans (congrArg q.val.val (congrArg Sum.inl heq.symm) |>.trans (hLink (j, false))))
    have hk' : b.2 ≠ k := by
      intro hb
      have heq : b = (b.1, k) := Prod.ext rfl hb
      exact Sum.inl_ne_inr (hEdge'.symm.trans (congrArg q.val.val (congrArg Sum.inl heq.symm) |>.trans (hLink (j, true))))
    exact ht ⟨j, a.1, b.1, a.2, i, b.2, k, hne, hi', hk', hMate _, hMate _, hEdge⟩

/-- The simple enlarged pairings that fail to be 3-colourable, conditioned on the central pair. -/
def badCentered (n : ℕ) : Set (CenteredPairings (Fin n × Fin 5)) :=
  {q | (centeredConfigurationEquiv n q).val ∈ simplePairings (n + 2) \ colourablePairings (n + 2)}

/-- The simple marked pairings with disjoint endpoints that fail the prescribed colouring test. -/
def badFourMarked (n : ℕ) : Set (FourMarkedConfigurations n) :=
  {s | (configurationMarks s.1).Disjoint ∧ s.2.val ∈ simplePairings n ∧ ¬ FourMarkedColourable s}

private def goodGeometry (n : ℕ) : Set (CenteredPairings (Fin n × Fin 5)) :=
  {q | Ready q ∧ OldMatesDistinct q ∧ ¬ RestoredEdgeException q}

/-- Valid, uncolourable centered pairings inject into the bad marked sample. -/
theorem ncard_badCentered_goodGeometry_le (n : ℕ) :
    (badCentered n ∩ goodGeometry n).ncard ≤ (badFourMarked n).ncard := by
  classical
  let B : Set (ReadyConfigurations n) :=
    {q | GoodInverseSurgery q ∧ q.val ∉ colourablePairings (n + 2)}
  have hc : (badCentered n ∩ goodGeometry n).ncard ≤ B.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let f (z : ↥(badCentered n ∩ goodGeometry n)) : B :=
      ⟨readyConfiguration z.val z.property.2.1, by
        obtain ⟨⟨hsimple, hbad⟩, hready, hdisj, hrestore⟩ := z.property
        obtain ⟨H, _, hH⟩ := hsimple
        exact ⟨goodInverseSurgery_of_geometry z.val hready hdisj hrestore
          ((Pairing.simpleGraph_eq_some_iff _ _).mp hH), hbad⟩⟩
    apply Nat.card_le_card_of_injective f
    intro x y heq
    apply Subtype.ext
    apply (centeredConfigurationEquiv n).injective
    apply Subtype.ext
    exact congrArg (fun z : B => z.val.val) heq
  exact hc.trans (ncard_badReadyConfigurations_le n)

/-- The finite conditional transfer bound used in the residue-two argument. -/
theorem fraction_badCentered_le (m : ℕ) :
    uniformEventFraction (badCentered (2 * m)) ≤
      204 / (10 * (m : ℝ) + 7) +
      ((badFourMarked (2 * m)).ncard : ℝ) / Nat.card (CenteredPairings (OldStub m)) := by
  let E := (goodGeometry (2 * m))ᶜ
  let F := badCentered (2 * m) ∩ goodGeometry (2 * m)
  have hsub : badCentered (2 * m) ⊆ E ∪ F := by
    intro x hx
    by_cases h : x ∈ goodGeometry (2 * m)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl h
  have hN : (badCentered (2 * m)).ncard ≤ E.ncard + (badFourMarked (2 * m)).ncard :=
    (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le E F).trans
      (Nat.add_le_add_left (ncard_badCentered_goodGeometry_le (2 * m)) _))
  calc
    _ ≤ uniformEventFraction E + ((badFourMarked (2 * m)).ncard : ℝ) /
        Nat.card (CenteredPairings (OldStub m)) := by
      rw [uniformEventFraction, uniformEventFraction, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
    _ ≤ _ := add_le_add (fraction_not_surgeryGeometry_le m) le_rfl

/-- The probability of a bad centered simple configuration is at most the
bad fraction in the ordered marked model plus the local exceptions. -/
theorem fraction_badCentered_le_markedFraction (m : ℕ) :
    uniformEventFraction (badCentered (2 * m)) ≤
      204 / (10 * (m : ℝ) + 7) + uniformEventFraction (badFourMarked (2 * m)) := by
  refine (fraction_badCentered_le m).trans (add_le_add le_rfl ?_)
  unfold uniformEventFraction
  have hcard : Nat.card (FourMarkedConfigurations (2 * m)) ≤
      Nat.card (CenteredPairings (OldStub m)) := by
    rw [Nat.card_congr (surgeryReadyConfigurationEquiv (2 * m)),
      Nat.card_congr (centeredConfigurationEquiv (2 * m))]
    let f (q : ReadyConfigurations (2 * m)) : CenteredConfigurations (2 * m) := ⟨q.val, q.property.1⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (congrArg (fun z : CenteredConfigurations (2 * m) => z.val) h))
  by_cases h : Nat.card (FourMarkedConfigurations (2 * m)) = 0
  · have hn := Set.ncard_le_card (badFourMarked (2 * m))
    rw [h] at hn
    simp [Nat.eq_zero_of_le_zero hn]
  · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
    exact_mod_cast hcard

end OpenProblems.QEDE060.SurgeryExceptional
