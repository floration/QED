import Solutions.QEDE060.DoubleSurgeryExceptionalBounds
import Solutions.QEDE060.SurgeryProbabilityTransfer

/-!
# Inverting two insertions simultaneously

The sixteen free partners determine all eight ordered marked edges. Removing
the four new vertices restores those edges and preserves all other pairs.
-/

namespace OpenProblems.QEDE060.DoubleSurgery

open PerfectPairing
open SurgeryExceptional (uniformEventFraction TriangleIndex triangleEmbedding triangleEvent)

variable {n : ℕ}

abbrev FullMarkedConfigurations (n : ℕ) :=
  Σ e : ActiveStub ↪ Stub n, MarkedOldPairings e

/-- Read the old half-edge labels directly from the sixteen active partners. -/
noncomputable def recoveredLabels (q : CenteredPairings n) (h : Geometry q) : ActiveStub ↪ Stub n := by
  let p := centeredFreeEquiv n q
  let f (a : ActiveStub) := Classical.choose (h.1 a)
  have hf (a : ActiveStub) : p.val (Sum.inr a) = Sum.inl (f a) := Classical.choose_spec (h.1 a)
  refine ⟨f, fun a b he => ?_⟩
  exact Sum.inr_injective (p.val.injective ((hf a).trans ((congrArg Sum.inl he).trans (hf b).symm)))

private theorem free_partner_active (q : CenteredPairings n) (h : Geometry q) (a : ActiveStub) :
    (centeredFreeEquiv n q).val (Sum.inr a) = Sum.inl (recoveredLabels q h a) :=
  Classical.choose_spec (h.1 a)

private theorem partner_active (q : CenteredPairings n) (h : Geometry q) (a : ActiveStub) :
    q.val.val (Sum.inl (Sum.inr a)) = Sum.inl (Sum.inl (recoveredLabels q h a)) :=
  (centeredFreeEquiv_partner q _).symm.trans (congrArg Sum.inl (free_partner_active q h a))

private theorem partner_old_marked (q : CenteredPairings n) (h : Geometry q) (a : ActiveStub) :
    q.val.val (Sum.inl (Sum.inl (recoveredLabels q h a))) = Sum.inl (Sum.inr a) :=
  (congrArg q.val.val (partner_active q h a)).symm.trans (q.val.involutive _)

private def centralPairing : PerfectPairing CentralStub :=
  ofInvolutive (fun a => (a.1, !a.2)) (fun a => by rcases a with ⟨i, b⟩; cases b <;> rfl)
    (fun a h => by
      rcases a with ⟨i, b⟩
      have hb := congrArg (fun z : CentralStub => z.2) h
      cases b <;> simp at hb)

private theorem partner_central (q : CenteredPairings n) (a : CentralStub) :
    q.val.val (Sum.inr a) = Sum.inr (centralPairing.val a) := by
  rcases a with ⟨i, b⟩
  cases b
  · exact q.property i
  · exact (congrArg q.val.val (q.property i)).symm.trans (q.val.involutive _)

private abbrev jointNewStub := ActiveStub ⊕ CentralStub

private abbrev rebracket (n : ℕ) : AllStub n ≃ Stub n ⊕ jointNewStub :=
  Equiv.sumAssoc (Stub n) ActiveStub CentralStub

private noncomputable def recoveredSpliced (q : CenteredPairings n) (h : Geometry q) :
    SplicedPairings (recoveredLabels q h) (Equiv.refl jointNewStub) centralPairing := by
  refine ⟨relabelEquiv (rebracket n) q.val, ?_, ?_⟩
  · intro a
    rw [relabelEquiv_apply]
    change rebracket n (q.val.val (Sum.inl (Sum.inl (recoveredLabels q h a)))) = _
    rw [partner_old_marked q h]
    rfl
  · intro a
    rw [relabelEquiv_apply]
    change rebracket n (q.val.val (Sum.inr a)) = _
    rw [partner_central]
    rfl

/-- Invert the two insertions, with the original pairing and all labels recovered. -/
noncomputable def recover (q : CenteredPairings n) (h : Geometry q) : FullMarkedConfigurations n :=
  ⟨recoveredLabels q h,
    (spliceMarkedEquiv (recoveredLabels q h) (Equiv.refl jointNewStub) centralPairing).symm
      (recoveredSpliced q h)⟩

private theorem full_splice_recover (q : CenteredPairings n) (h : Geometry q) :
    spliceMarkedEquiv (recover q h).1 (Equiv.refl jointNewStub) centralPairing (recover q h).2 =
      recoveredSpliced q h :=
  (spliceMarkedEquiv (recoveredLabels q h) (Equiv.refl jointNewStub) centralPairing).apply_symm_apply _

/-- The simultaneous inverse recovers the enlarged pairing uniquely. -/
theorem recover_injective (n : ℕ) : Function.Injective
    (fun q : {q : CenteredPairings n // Geometry q} => recover q.val q.property) := by
  let E := relabelEquiv (rebracket n)
  let F (z : FullMarkedConfigurations n) :=
    (spliceMarkedEquiv z.1 (Equiv.refl jointNewStub) centralPairing z.2).val
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply E.injective
  have he := congrArg F hab
  change (spliceMarkedEquiv _ _ _ _).val = (spliceMarkedEquiv _ _ _ _).val at he
  rw [full_splice_recover a.val a.property, full_splice_recover b.val b.property] at he
  exact he

private theorem original_partner_unused (q : CenteredPairings n) (h : Geometry q) (x : Stub n)
    (hx : x ∉ Set.range (recover q h).1) :
    q.val.val (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl ((recover q h).2.val.val x)) := by
  have he := spliceMarkedEquiv_apply_unused (recover q h).1 (Equiv.refl jointNewStub)
    centralPairing (recover q h).2 hx
  rw [full_splice_recover] at he
  change (relabelEquiv (rebracket n) q.val).val (Sum.inl x) = _ at he
  rw [relabelEquiv_apply] at he
  apply (rebracket n).injective
  exact he

private theorem labels_vertex_injective (q : CenteredPairings n) (h : Geometry q) :
    Function.Injective (fun a => ((recover q h).1 a).1) := by
  intro a b he
  by_contra hn
  have hx : (recoveredLabels q h b).1 = (recoveredLabels q h a).1 := he.symm
  have hxb : recoveredLabels q h b =
      ((recoveredLabels q h a).1, (recoveredLabels q h b).2) := Prod.ext hx rfl
  exact h.2.1 a b hn (recoveredLabels q h a).1 (recoveredLabels q h a).2 (recoveredLabels q h b).2
    ⟨free_partner_active q h a, (free_partner_active q h b).trans (congrArg Sum.inl hxb)⟩

abbrev oldVertex (u : Fin n) : Fin (n + 2 + 2) := Fin.castAdd 2 (Fin.castAdd 2 u)

private theorem original_edge_absent (q : CenteredPairings n) (h : Geometry q)
    {H : SimpleGraph (Fin (n + 2 + 2))} (hH : (centeredConfigurationEquiv n q).val.Realizes H)
    (j : Fin 8) :
    ¬ H.Adj (oldVertex ((recover q h).1 (j, false)).1) (oldVertex ((recover q h).1 (j, true)).1) := by
  let p := (centeredConfigurationEquiv n q).val
  let u := recoveredLabels q h (j, false)
  let v := recoveredLabels q h (j, true)
  change ¬ H.Adj (oldVertex u.1) (oldVertex v.1)
  intro he
  obtain ⟨i, hi⟩ := (hH.bijective (oldVertex u.1)).surjective ⟨oldVertex v.1, he⟩
  let k := (p.partner (oldVertex u.1, i)).2
  have hEdge : q.val.val (Sum.inl (Sum.inl (u.1, i))) = Sum.inl (Sum.inl (v.1, k)) := by
    apply (appendDoubleStubEquiv n).injective
    rw [← centeredConfiguration_partner q]
    apply Prod.ext
    · exact congrArg Subtype.val hi
    · rfl
  have hBack : q.val.val (Sum.inl (Sum.inl (v.1, k))) = Sum.inl (Sum.inl (u.1, i)) :=
    (congrArg q.val.val hEdge).symm.trans (q.val.involutive _)
  have hu : u.2 ≠ i := by
    intro hi'
    have heq : u = (u.1, i) := Prod.ext rfl hi'
    have hl := partner_old_marked q h (j, false)
    change q.val.val (Sum.inl (Sum.inl u)) = _ at hl
    rw [heq, hEdge] at hl
    exact Sum.inl_ne_inr (Sum.inl_injective hl)
  have hv : v.2 ≠ k := by
    intro hk'
    have heq : v = (v.1, k) := Prod.ext rfl hk'
    have hl := partner_old_marked q h (j, true)
    change q.val.val (Sum.inl (Sum.inl v)) = _ at hl
    rw [heq, hBack] at hl
    exact Sum.inl_ne_inr (Sum.inl_injective hl)
  have huv : u.1 ≠ v.1 := fun hv => by
    have hb := labels_vertex_injective q h hv
    exact Bool.false_ne_true (congrArg Prod.snd hb)
  let a : TriangleIndex n 8 := (j, ⟨(u.1, v.1), huv⟩, ⟨(u.2, i), hu⟩, ⟨(v.2, k), hv⟩)
  apply h.2.2 a
  intro s
  fin_cases s
  · exact free_partner_active q h (j, false)
  · exact free_partner_active q h (j, true)
  · apply Sum.inl_injective
    exact (centeredFreeEquiv_partner q _).trans hEdge

/-- The original pairing in the usual configuration indexing. -/
def originalPairing (s : FullMarkedConfigurations n) : Pairing n := (Pairing.equivPerfect n).symm s.2.val

private theorem original_pair_marked (s : FullMarkedConfigurations n) (a : ActiveStub) :
    (originalPairing s).partner (s.1 a) = s.1 (a.1, !a.2) := by
  rcases a with ⟨j, b⟩
  cases b
  · exact s.2.property j
  · exact (congrArg (originalPairing s).partner (s.2.property j)).symm.trans
      ((originalPairing s).involutive _)

/-- The simultaneous inverse recovers a simple configuration. -/
theorem recover_simple (q : CenteredPairings n) (h : Geometry q)
    {H : SimpleGraph (Fin (n + 2 + 2))} (hH : (centeredConfigurationEquiv n q).val.Realizes H) :
    originalPairing (recover q h) ∈ simplePairings n := by
  let s := recover q h
  let p := originalPairing s
  let Q := (centeredConfigurationEquiv n q).val
  have hdis := labels_vertex_injective q h
  have hOld (x : Stub n) (hx : x ∉ Set.range s.1) :
      Q.mateVertex (oldVertex x.1) x.2 = oldVertex (p.partner x).1 := by
    change (Q.partner (appendDoubleStubEquiv n (Sum.inl (Sum.inl x)))).1 = _
    rw [centeredConfiguration_partner q, original_partner_unused q h x hx]
    rfl
  have hMix (a : ActiveStub) (x : Stub n) (hx : x ∉ Set.range s.1)
      (h0 : x.1 = (s.1 a).1) : (p.partner x).1 ≠ (p.partner (s.1 a)).1 := by
    intro h1
    have he := hH.adjacent (oldVertex x.1) x.2
    change H.Adj (oldVertex x.1) (Q.mateVertex (oldVertex x.1) x.2) at he
    rw [hOld x hx, h0, h1, original_pair_marked] at he
    rcases a with ⟨j, b⟩
    cases b
    · exact original_edge_absent q h hH j he
    · exact original_edge_absent q h hH j (H.adj_symm he)
  apply (Pairing.mem_simplePairings_iff_incidence _).mpr
  refine ⟨?_, ?_⟩
  · intro x i he
    change (p.partner (x, i)).1 = x at he
    by_cases h : (x, i) ∈ Set.range s.1
    · obtain ⟨⟨j, b⟩, hb⟩ := h
      have he' : (p.partner (s.1 (j, b))).1 = (s.1 (j, b)).1 := by simpa only [hb] using he
      rw [original_pair_marked] at he'
      have hn := congrArg Prod.snd (hdis he')
      cases b <;> contradiction
    · have hq := hH.adjacent (oldVertex x) i
      change H.Adj (oldVertex x) (Q.mateVertex (oldVertex x) i) at hq
      rw [hOld (x, i) h, he] at hq
      exact H.irrefl hq
  · intro x i j he
    change (p.partner (x, i)).1 = (p.partner (x, j)).1 at he
    by_cases hi : (x, i) ∈ Set.range s.1
    · obtain ⟨a, ha⟩ := hi
      by_cases hj : (x, j) ∈ Set.range s.1
      · obtain ⟨b, hb⟩ := hj
        have hab := hdis (show (s.1 a).1 = (s.1 b).1 by rw [ha, hb])
        exact congrArg Prod.snd (ha.symm.trans (hab ▸ hb))
      · exact (hMix a (x, j) hj (congrArg Prod.fst ha).symm
          (he.symm.trans (congrArg (Prod.fst ∘ p.partner) ha).symm)).elim
    · by_cases hj : (x, j) ∈ Set.range s.1
      · obtain ⟨b, hb⟩ := hj
        exact (hMix b (x, i) hi (congrArg Prod.fst hb).symm
          (he.trans (congrArg (Prod.fst ∘ p.partner) hb).symm)).elim
      · apply (hH.bijective (oldVertex x)).injective
        apply Subtype.ext
        change Q.mateVertex (oldVertex x) i = Q.mateVertex (oldVertex x) j
        rw [hOld (x, i) hi, hOld (x, j) hj, he]

/-- The four marks belonging to one of the two insertions. -/
def groupLabels (e : ActiveStub ↪ Stub n) (i : Fin 2) : Fin 4 × Bool ↪ Stub n :=
  ⟨fun a => e (activeIndex i a), fun a b he => by
    have h := e.injective he
    have hp : (i, a.1) = (i, b.1) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hb : a.2 = b.2 := congrArg (fun z : ActiveStub => z.2) h
    exact Prod.ext (congrArg (fun z : Fin 2 × Fin 4 => z.2) hp) hb⟩

/-- The input admits a single compatible colouring for both groups of marks. -/
def FullMarkedColourable (s : FullMarkedConfigurations n) : Prop :=
  ∃ G : SimpleGraph (Fin n), (originalPairing s).Realizes G ∧
    ∃ c : G.Coloring (Fin 3), ∀ i, (configurationMarks (groupLabels s.1 i)).HasColours c

private abbrev vertexDoubleEquiv (n : ℕ) : (Fin n ⊕ Fin 2) ⊕ Fin 2 ≃ Fin (n + 2 + 2) :=
  ((finSumFinEquiv : Fin n ⊕ Fin 2 ≃ Fin (n + 2)).sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv

private def newColouring (c : Fin n → Fin 3) : Fin (n + 2 + 2) → Fin 3 :=
  Sum.elim (Sum.elim c surgeryNewColour) surgeryNewColour ∘ (vertexDoubleEquiv n).symm

private theorem newColouring_apply (c : Fin n → Fin 3) (x : (Fin n ⊕ Fin 2) ⊕ Fin 2) :
    newColouring c (vertexDoubleEquiv n x) = Sum.elim (Sum.elim c surgeryNewColour) surgeryNewColour x := by
  simp [newColouring]

@[simp] private theorem newColouring_oldStub (c : Fin n → Fin 3) (x : Stub n) :
    newColouring c (appendDoubleStubEquiv n (Sum.inl (Sum.inl x))).1 = c x.1 :=
  newColouring_apply c (Sum.inl (Sum.inl x.1))

@[simp] private theorem newColouring_activeStub (c : Fin n → Fin 3) (i : Fin 2) (a : Fin 4 × Bool) :
    newColouring c (appendDoubleStubEquiv n (Sum.inl (Sum.inr (activeIndex i a)))).1 =
      surgeryNewColour (surgeryLinkStub a).1 := by
  fin_cases i
  · change newColouring c (appendDoubleStubEquiv n (Sum.inl (Sum.inr (activeIndex 0 a)))).1 = _
    rw [appendDoubleStubEquiv_first_active]
    exact newColouring_apply c (Sum.inl (Sum.inr (surgeryLinkStub a).1))
  · change newColouring c (appendDoubleStubEquiv n (Sum.inl (Sum.inr (activeIndex 1 a)))).1 = _
    rw [appendDoubleStubEquiv_second_active]
    exact newColouring_apply c (Sum.inr (surgeryLinkStub a).1)

@[simp] private theorem newColouring_centralStub (c : Fin n → Fin 3) (i : Fin 2) (b : Bool) :
    newColouring c (appendDoubleStubEquiv n (Sum.inr (i, b))).1 = surgeryNewColour (if b then 1 else 0) := by
  rw [appendDoubleStubEquiv_central]
  fin_cases i <;> cases b
  · exact newColouring_apply c (Sum.inl (Sum.inr 0))
  · exact newColouring_apply c (Sum.inl (Sum.inr 1))
  · exact newColouring_apply c (Sum.inr 0)
  · exact newColouring_apply c (Sum.inr 1)

/-- A compatible colouring of the recovered simple marked pairing extends to the original enlarged graph. -/
theorem recover_colourable (q : CenteredPairings n) (h : Geometry q)
    {H : SimpleGraph (Fin (n + 2 + 2))} (hH : (centeredConfigurationEquiv n q).val.Realizes H)
    (hc : FullMarkedColourable (recover q h)) : H.Colorable 3 := by
  obtain ⟨G, hG, c, hc⟩ := hc
  let d := newColouring c
  have hEndpoint (a : ActiveStub) :
      d (appendDoubleStubEquiv n (Sum.inl (Sum.inl (recoveredLabels q h a)))).1 ≠
        d (appendDoubleStubEquiv n (Sum.inl (Sum.inr a))).1 := by
    obtain ⟨i, b, rfl⟩ := activeIndex_surjective a
    change newColouring c _ ≠ newColouring c _
    rw [newColouring_oldStub, newColouring_activeStub]
    exact configurationMarks_avoid (hc i) b
  have hProper (x : AllStub n) :
      d (appendDoubleStubEquiv n x).1 ≠ d (appendDoubleStubEquiv n (q.val.val x)).1 := by
    rcases x with ((x | a) | a)
    · by_cases hx : x ∈ Set.range (recover q h).1
      · obtain ⟨a, rfl⟩ := hx
        rw [show (recover q h).1 a = recoveredLabels q h a from rfl, partner_old_marked q h]
        exact hEndpoint a
      · rw [original_partner_unused q h x hx]
        change newColouring c _ ≠ newColouring c _
        rw [newColouring_oldStub, newColouring_oldStub]
        exact c.valid (hG.adjacent x.1 x.2)
    · rw [partner_active q h]
      exact (hEndpoint a).symm
    · rcases a with ⟨i, b⟩
      rw [partner_central]
      change newColouring c (appendDoubleStubEquiv n (Sum.inr (i, b))).1 ≠
        newColouring c (appendDoubleStubEquiv n (Sum.inr (i, !b))).1
      rw [newColouring_centralStub, newColouring_centralStub]
      cases b <;> decide
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro u v huv
  obtain ⟨s, hs⟩ := (hH.bijective u).surjective ⟨v, huv⟩
  obtain ⟨x, hx⟩ := (appendDoubleStubEquiv n).surjective (u, s)
  have he := hProper x
  rw [← centeredConfiguration_partner q, hx] at he
  exact he.trans_eq (congrArg d (congrArg Subtype.val hs))

/-- The bad event among simple enlarged configurations with both centers prescribed. -/
def badCentered (n : ℕ) : Set (CenteredPairings n) :=
  {q | (centeredConfigurationEquiv n q).val ∈
    simplePairings (n + 2 + 2) \ colourablePairings (n + 2 + 2)}

/-- The bad event among old simple configurations carrying eight ordered disjoint marks. -/
def badFullMarked (n : ℕ) : Set (FullMarkedConfigurations n) :=
  {s | Function.Injective (fun a => (s.1 a).1) ∧
    originalPairing s ∈ simplePairings n ∧ ¬ FullMarkedColourable s}

private def goodGeometry (n : ℕ) : Set (CenteredPairings n) := {q | Geometry q}

private theorem recover_mem_badFullMarked (q : CenteredPairings n) (h : Geometry q)
    (hb : q ∈ badCentered n) : recover q h ∈ badFullMarked n := by
  obtain ⟨hsimple, hbad⟩ := hb
  obtain ⟨G, hreg, hG⟩ := hsimple
  have he := (Pairing.simpleGraph_eq_some_iff _ _).mp hG
  exact ⟨labels_vertex_injective q h, recover_simple q h he,
    fun hc => hbad ⟨G, ⟨hreg, recover_colourable q h he hc⟩, hG⟩⟩

/-- Valid, uncolourable centered pairings inject into the bad marked sample. -/
theorem ncard_badCentered_goodGeometry_le (n : ℕ) :
    (badCentered n ∩ goodGeometry n).ncard ≤ (badFullMarked n).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let f (z : ↥(badCentered n ∩ goodGeometry n)) : ↥(badFullMarked n) :=
    ⟨recover z.val z.property.2, recover_mem_badFullMarked z.val z.property.2 z.property.1⟩
  apply Nat.card_le_card_of_injective f
  intro a b hab
  let a' : {q : CenteredPairings n // Geometry q} := ⟨a.val, a.property.2⟩
  let b' : {q : CenteredPairings n // Geometry q} := ⟨b.val, b.property.2⟩
  have he : recover a'.val a'.property = recover b'.val b'.property :=
    congrArg (fun z : ↥(badFullMarked n) => z.val) hab
  exact Subtype.ext (congrArg (fun z : {q : CenteredPairings n // Geometry q} => z.val)
    (recover_injective n (a₁ := a') (a₂ := b') he))

/-- The numerator of the two-center bad probability is bounded by the local
exceptions and the bad probability in the eight-mark experiment. -/
theorem fraction_badCentered_le (m : ℕ) :
    uniformEventFraction (badCentered (2 * m)) ≤
      1328 / (10 * (m : ℝ) + 15) +
      ((badFullMarked (2 * m)).ncard : ℝ) / Nat.card (CenteredPairings (2 * m)) := by
  let E := (goodGeometry (2 * m))ᶜ
  let F := badCentered (2 * m) ∩ goodGeometry (2 * m)
  have hsub : badCentered (2 * m) ⊆ E ∪ F := by
    intro x hx
    by_cases h : x ∈ goodGeometry (2 * m)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl h
  have hN : (badCentered (2 * m)).ncard ≤ E.ncard + (badFullMarked (2 * m)).ncard :=
    (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le E F).trans
      (Nat.add_le_add_left (ncard_badCentered_goodGeometry_le (2 * m)) _))
  calc
    _ ≤ uniformEventFraction E + ((badFullMarked (2 * m)).ncard : ℝ) /
        Nat.card (CenteredPairings (2 * m)) := by
      rw [uniformEventFraction, uniformEventFraction, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
    _ ≤ _ := add_le_add (fraction_not_geometry_le m) le_rfl

private noncomputable def spliceAll (z : FullMarkedConfigurations n) : CenteredPairings n := by
  let p := spliceMarkedEquiv z.1 (Equiv.refl jointNewStub) centralPairing z.2
  refine ⟨relabelEquiv (rebracket n).symm p.val, fun i => ?_⟩
  rw [relabelEquiv_apply, Equiv.symm_symm]
  exact congrArg (rebracket n).symm (p.property.2 (i, false))

private theorem spliceAll_injective (n : ℕ) : Function.Injective (spliceAll (n := n)) := by
  let E := relabelEquiv (rebracket n).symm
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  let A := spliceMarkedEquiv a (Equiv.refl jointNewStub) centralPairing p
  let B := spliceMarkedEquiv b (Equiv.refl jointNewStub) centralPairing q
  have hAB : A.val = B.val := E.injective (congrArg Subtype.val h)
  have hab : a = b := by
    apply Function.Embedding.ext
    intro i
    apply Sum.inl_injective
    apply A.val.val.injective
    exact (A.property.1 i).trans (hAB ▸ (B.property.1 i).symm)
  subst b
  have hsub : A = B := Subtype.ext hAB
  have hpq : p = q := (spliceMarkedEquiv a (Equiv.refl jointNewStub) centralPairing).injective hsub
  rw [hpq]

/-- The bad conditional fraction is bounded by the corresponding uniform
fraction in the ordered eight-mark model plus the local exceptions. -/
theorem fraction_badCentered_le_markedFraction (m : ℕ) :
    uniformEventFraction (badCentered (2 * m)) ≤
      1328 / (10 * (m : ℝ) + 15) + uniformEventFraction (badFullMarked (2 * m)) := by
  refine (fraction_badCentered_le m).trans (add_le_add le_rfl ?_)
  unfold uniformEventFraction
  have hcard := Nat.card_le_card_of_injective (spliceAll (n := 2 * m)) (spliceAll_injective (2 * m))
  by_cases h : Nat.card (FullMarkedConfigurations (2 * m)) = 0
  · have hn := Set.ncard_le_card (badFullMarked (2 * m))
    rw [h] at hn
    simp [Nat.eq_zero_of_le_zero hn]
  · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
    exact_mod_cast hcard

end OpenProblems.QEDE060.DoubleSurgery
