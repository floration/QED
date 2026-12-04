import Solutions.QEDE060.MarkedColourSurgery
import Solutions.QEDE060.MarkedPairingSurgery
import Solutions.QEDE060.PairingSimplicity

/-!
# Labelled pairing surgery and its graph

When the old configuration represents a simple graph and the eight marked
vertices are distinct, the pairing surgery represents the graph obtained by
splitting the four edges.
-/

namespace OpenProblems.QEDE060

open PerfectPairing

variable {n : ℕ}

private abbrev vertexEquiv (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := finSumFinEquiv

private abbrev edgeIndex (i j : Fin 2) : Fin 4 := finProdFinEquiv (i, j)

private def endIndex (k : Fin 2) : Bool := k = 1

private theorem endIndex_injective : Function.Injective endIndex := by decide

/-- The vertex endpoints underlying the prescribed half-edges. -/
def configurationMarks (e : Fin 4 × Bool ↪ Fin n × Fin 5) : SurgeryMarks (Fin n) :=
  fun i j k => (e (edgeIndex i j, endIndex k)).1

private theorem link_group (i j : Fin 2) (k : Bool) :
    (surgeryLinkStub (edgeIndex i j, k)).1 = i := by decide +kernel +revert

private theorem mark_adjacent {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    {p : MarkedOldConfigurations e} {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G) :
    (configurationMarks e).Present G := by
  intro i j
  simpa only [configurationMarks, show endIndex 0 = false by decide,
    show endIndex 1 = true by decide, p.property] using
    hG.adjacent (e (edgeIndex i j, false)).1 (e (edgeIndex i j, false)).2

private theorem labelledE_covered (a : Fin 4 × Bool) :
    ∃ i j k : Fin 2, a = (edgeIndex i j, endIndex k) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  rcases he : e.symm a.1 with ⟨i, j⟩
  have h : edgeIndex i j = a.1 := by simpa only [he] using e.apply_symm_apply a.1
  rcases a with ⟨t, b⟩
  cases b
  · exact ⟨i, j, 0, by rw [h]; rfl⟩
  · exact ⟨i, j, 1, by rw [h]; rfl⟩

private theorem old_partner_marked {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) (j : Fin 4) (b : Bool) :
    p.val.partner (e (j, b)) = e (j, !b) := by
  cases b
  · exact p.property j
  · exact (p.property j) ▸ p.val.involutive (e (j, false))

private theorem old_incidence_marked {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G)
    (x : Fin n × Fin 5) :
    (configurationMarks e).marked x.1 (p.val.partner x).1 ↔ x ∈ Set.range e := by
  constructor
  · rintro ⟨i, j, h | h⟩
    · have h₀ : x.1 = (e (edgeIndex i j, false)).1 := h.1
      have h₁ : (p.val.partner x).1 = (e (edgeIndex i j, true)).1 := h.2
      let a := e (edgeIndex i j, false)
      have he : x = a := by
        apply Prod.ext h₀
        apply (hG.bijective x.1).injective
        apply Subtype.ext
        change (p.val.partner x).1 = (p.val.partner (x.1, a.2)).1
        rw [h₀]
        exact h₁.trans (congrArg Prod.fst (p.property (edgeIndex i j))).symm
      exact ⟨(edgeIndex i j, false), he.symm⟩
    · have h₀ : x.1 = (e (edgeIndex i j, true)).1 := h.1
      have h₁ : (p.val.partner x).1 = (e (edgeIndex i j, false)).1 := h.2
      let a := e (edgeIndex i j, true)
      have he : x = a := by
        apply Prod.ext h₀
        apply (hG.bijective x.1).injective
        apply Subtype.ext
        change (p.val.partner x).1 = (p.val.partner (x.1, a.2)).1
        rw [h₀]
        exact h₁.trans (congrArg Prod.fst (old_partner_marked p (edgeIndex i j) true)).symm
      exact ⟨(edgeIndex i j, true), he.symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, j, k, rfl⟩ := labelledE_covered a
    rw [old_partner_marked]
    fin_cases k
    · exact ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, Or.inr ⟨rfl, rfl⟩⟩

private abbrev WholeStub (n : ℕ) := (Fin n × Fin 5) ⊕ NewSurgeryStub

private def stubVertex : WholeStub n → Fin n ⊕ Fin 2 := Sum.map Prod.fst Prod.fst

private theorem appended_vertex (x : WholeStub n) :
    (appendSurgeryStubEquiv n x).1 = vertexEquiv n (stubVertex x) := by cases x <;> rfl

private theorem partner_link {e : Fin 4 × Bool ↪ Fin n × Fin 5} (q : MarkedNewConfigurations e)
    (a : Fin 4 × Bool) :
    q.val.partner (appendSurgeryStubEquiv n (Sum.inr (surgeryLinkStub a))) =
      appendSurgeryStubEquiv n (Sum.inl (e a)) :=
  (q.property.1 a) ▸ q.val.involutive (appendSurgeryStubEquiv n (Sum.inl (e a)))

private theorem partner_central {e : Fin 4 × Bool ↪ Fin n × Fin 5} (q : MarkedNewConfigurations e)
    (b : Bool) :
    q.val.partner (appendSurgeryStubEquiv n (Sum.inr (surgeryStubEquiv (Sum.inr b)))) =
      appendSurgeryStubEquiv n (Sum.inr (surgeryStubEquiv (Sum.inr (!b)))) := by
  cases b
  · exact q.property.2
  · change q.val.partner (appendSurgeryStubEquiv n (Sum.inr (1, 4))) =
      appendSurgeryStubEquiv n (Sum.inr (0, 4))
    exact (congrArg q.val.partner q.property.2).symm.trans (q.val.involutive _)

private theorem map_degree (H : SimpleGraph (Fin n ⊕ Fin 2))
    (hH : ∀ x, (H.neighborSet x).ncard = 5) : IsFiveRegular (H.map (vertexEquiv n)) := by
  intro u
  let E := SimpleGraph.Iso.map (vertexEquiv n) H
  let v := E.symm u
  have h := Nat.card_congr (E.mapNeighborSet v)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hH, E.apply_symm_apply] at h
  exact h.symm

private theorem realizes_of_adjacency {p : Pairing n} {G : SimpleGraph (Fin n)}
    (hd : IsFiveRegular G) (h : ∀ u v, G.Adj u v ↔ ∃ i : Fin 5, (p.partner (u, i)).1 = v) :
    p.Realizes G := by
  classical
  let hadj (u : Fin n) (i : Fin 5) : G.Adj u (p.partner (u, i)).1 := (h _ _).mpr ⟨i, rfl⟩
  refine ⟨hadj, fun u => ?_⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro v
    obtain ⟨i, hi⟩ := (h u v.val).mp v.property
    exact ⟨i, Subtype.ext hi⟩
  · rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, hd u]

/-- The labelled simple graph after the configuration surgery. -/
def configurationSurgeryGraph (G : SimpleGraph (Fin n))
    (e : Fin 4 × Bool ↪ Fin n × Fin 5) : SimpleGraph (Fin (n + 2)) :=
  (markedColourSurgery G (configurationMarks e)).map (vertexEquiv n)

private theorem relation_iff {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G)
    (u v : Fin n ⊕ Fin 2) :
    (markedColourSurgery G (configurationMarks e)).Adj u v ↔
      ∃ a : WholeStub n, stubVertex a = u ∧
        ((markedSurgeryConfigurationEquiv e p).val.partner (appendSurgeryStubEquiv n a)).1 =
          vertexEquiv n v := by
  let q := markedSurgeryConfigurationEquiv e p
  let m := configurationMarks e
  let H := markedColourSurgery G m
  change H.Adj u v ↔ ∃ a : WholeStub n, stubVertex a = u ∧
    (q.val.partner (appendSurgeryStubEquiv n a)).1 = vertexEquiv n v
  have hOld (a : Fin n × Fin 5) (ha : a ∉ Set.range e) :
      (q.val.partner (appendSurgeryStubEquiv n (Sum.inl a))).1 =
        vertexEquiv n (Sum.inl (p.val.partner a).1) := by
    rw [markedSurgeryConfigurationEquiv_apply_unused e p ha, appended_vertex]
    rfl
  have hOut (i j k : Fin 2) :
      (q.val.partner (appendSurgeryStubEquiv n (Sum.inl (e (edgeIndex i j, endIndex k))))).1 =
        vertexEquiv n (Sum.inr i) := by
    rw [q.property.1, appended_vertex]
    change vertexEquiv n (Sum.inr (surgeryLinkStub (edgeIndex i j, endIndex k)).1) = _
    rw [link_group]
  have hIn (i j k : Fin 2) :
      (q.val.partner (appendSurgeryStubEquiv n
        (Sum.inr (surgeryLinkStub (edgeIndex i j, endIndex k))))).1 =
        vertexEquiv n (Sum.inl (m i j k)) := by
    rw [partner_link q, appended_vertex]
    rfl
  have hMid (b : Bool) :
      (q.val.partner (appendSurgeryStubEquiv n (Sum.inr (surgeryStubEquiv (Sum.inr b))))).1 =
        vertexEquiv n (Sum.inr (if b then 0 else 1)) := by
    rw [partner_central q, appended_vertex]
    cases b <;> rfl
  constructor
  · intro huv
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        obtain ⟨hxy, hm⟩ : G.Adj x y ∧ ¬m.marked x y := huv
        obtain ⟨i, hi⟩ := (hG.bijective x).surjective ⟨y, hxy⟩
        have he : (p.val.partner (x, i)).1 = y := congrArg Subtype.val hi
        have ha : (x, i) ∉ Set.range e := by
          intro ha
          apply hm
          simpa only [he] using (old_incidence_marked p hG (x, i)).mpr ha
        exact ⟨Sum.inl (x, i), rfl, (hOld (x, i) ha).trans (congrArg (vertexEquiv n ∘ Sum.inl) he)⟩
      | inr i =>
        obtain ⟨j, k, rfl⟩ : m.touches i x := huv
        exact ⟨Sum.inl (e (edgeIndex i j, endIndex k)), rfl, hOut i j k⟩
    | inr i =>
      cases v with
      | inl x =>
        obtain ⟨j, k, rfl⟩ : m.touches i x := huv
        refine ⟨Sum.inr (surgeryLinkStub (edgeIndex i j, endIndex k)), ?_, hIn i j k⟩
        change Sum.inr _ = Sum.inr i
        rw [link_group]
      | inr j =>
        change i ≠ j at huv
        fin_cases i <;> fin_cases j
        · exact (huv rfl).elim
        · exact ⟨Sum.inr (surgeryStubEquiv (Sum.inr false)), rfl, hMid false⟩
        · exact ⟨Sum.inr (surgeryStubEquiv (Sum.inr true)), rfl, hMid true⟩
        · exact (huv rfl).elim
  · rintro ⟨a, rfl, hv⟩
    cases a with
    | inl x =>
      by_cases hx : x ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨i, j, k, rfl⟩ := labelledE_covered a
        have he : v = Sum.inr i := (vertexEquiv n).injective (hv.symm.trans (hOut i j k))
        subst v
        exact ⟨j, k, rfl⟩
      · have he : v = Sum.inl (p.val.partner x).1 :=
          (vertexEquiv n).injective (hv.symm.trans (hOld x hx))
        subst v
        exact ⟨hG.adjacent x.1 x.2, fun hm => hx ((old_incidence_marked p hG x).mp hm)⟩
    | inr x =>
      obtain ⟨b, rfl⟩ := surgeryStubEquiv.surjective x
      cases b with
      | inl a =>
        obtain ⟨i, j, k, rfl⟩ := labelledE_covered a
        rw [surgeryStubEquiv_link] at hv ⊢
        have he : v = Sum.inl (m i j k) :=
          (vertexEquiv n).injective (hv.symm.trans (hIn i j k))
        subst v
        change m.touches (surgeryLinkStub (edgeIndex i j, endIndex k)).1 (m i j k)
        rw [link_group]
        exact ⟨j, k, rfl⟩
      | inr b =>
        have he : v = Sum.inr (if b then 0 else 1) :=
          (vertexEquiv n).injective (hv.symm.trans (hMid b))
        subst v
        change (surgeryStubEquiv (Sum.inr b)).1 ≠ (if b then 0 else 1)
        cases b <;> decide

/-- The pairing with ordered marks realizes the expected graph after insertion. -/
theorem configurationSurgery_realizes {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G)
    (hreg : IsFiveRegular G) (hd : (configurationMarks e).Disjoint) :
    (markedSurgeryConfigurationEquiv e p).val.Realizes (configurationSurgeryGraph G e) := by
  let H := markedColourSurgery G (configurationMarks e)
  have hdg : IsFiveRegular (configurationSurgeryGraph G e) :=
    map_degree H (markedColourSurgery_fiveRegular hd (mark_adjacent hG) hreg)
  apply realizes_of_adjacency hdg
  intro u v
  obtain ⟨x, rfl⟩ := (vertexEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (vertexEquiv n).surjective v
  change (H.map ((vertexEquiv n) : Fin n ⊕ Fin 2 → Fin (n + 2))).Adj
    (vertexEquiv n x) (vertexEquiv n y) ↔ _
  rw [show (H.map (vertexEquiv n)).Adj (vertexEquiv n x) (vertexEquiv n y) ↔ H.Adj x y from
    SimpleGraph.map_adj_apply (f := (vertexEquiv n).toEmbedding), relation_iff p hG]
  constructor
  · rintro ⟨a, ha, hp⟩
    refine ⟨(appendSurgeryStubEquiv n a).2, ?_⟩
    rw [← ha, ← appended_vertex]
    exact hp
  · rintro ⟨i, hi⟩
    obtain ⟨a, ha⟩ := (appendSurgeryStubEquiv n).surjective (vertexEquiv n x, i)
    refine ⟨a, ?_, by rwa [ha]⟩
    apply (vertexEquiv n).injective
    rw [← appended_vertex, ha]

/-- A compatible old colouring certifies a simple, 3-colourable enlarged configuration. -/
theorem configurationSurgery_mem_colourablePairings {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G)
    (hreg : IsFiveRegular G) (hd : (configurationMarks e).Disjoint)
    {c : G.Coloring (Fin 3)} (hc : (configurationMarks e).HasColours c) :
    (markedSurgeryConfigurationEquiv e p).val ∈ colourablePairings (n + 2) := by
  refine ⟨configurationSurgeryGraph G e, ⟨?_, ?_⟩, ?_⟩
  · exact map_degree _ (markedColourSurgery_fiveRegular hd (mark_adjacent hG) hreg)
  · exact (markedColourSurgery_colorable hc).map (vertexEquiv n).toEmbedding
  · exact (Pairing.simpleGraph_eq_some_iff _ _).mpr (configurationSurgery_realizes p hG hreg hd)

/-- The extension of a given compatible colouring, in the configuration's vertex labels. -/
def configurationSurgery_colouring {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 3)} (hc : (configurationMarks e).HasColours c) :
    (configurationSurgeryGraph G e).Coloring (Fin 3) :=
  (markedColourSurgery_colouring hc).comp
    (SimpleGraph.Iso.map (vertexEquiv n) (markedColourSurgery G (configurationMarks e))).symm.toHom

@[simp]
theorem configurationSurgery_colouring_old {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 3)} (hc : (configurationMarks e).HasColours c)
    (v : Fin n) : configurationSurgery_colouring hc (Fin.castAdd 2 v) = c v := by
  change markedColourSurgery_colouring hc ((vertexEquiv n).symm (vertexEquiv n (.inl v))) = c v
  rw [Equiv.symm_apply_apply, markedColourSurgery_colouring_old]

/-- Carry the marks of the second surgery onto the old vertices in the first enlargement. -/
def liftConfigurationMarks (e : Fin 4 × Bool ↪ Fin n × Fin 5) :
    Fin 4 × Bool ↪ Fin (n + 2) × Fin 5 :=
  e.trans (Function.Embedding.inl.trans (appendSurgeryStubEquiv n).toEmbedding)

@[simp]
theorem configurationMarks_lift (e : Fin 4 × Bool ↪ Fin n × Fin 5) (i j k : Fin 2) :
    configurationMarks (liftConfigurationMarks e) i j k = Fin.castAdd 2 (configurationMarks e i j k) :=
  rfl

/-- A second set of disjoint marked edges remains prescribed after the first surgery. -/
noncomputable def carryMarkedConfiguration {e₁ e₂ : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e₁) (h₂ : ∀ j, p.val.partner (e₂ (j, false)) = e₂ (j, true))
    (hsep : Disjoint (Set.range e₁) (Set.range e₂)) :
    MarkedOldConfigurations (liftConfigurationMarks e₂) := by
  refine ⟨(markedSurgeryConfigurationEquiv e₁ p).val, fun j => ?_⟩
  exact (markedSurgeryConfigurationEquiv_apply_unused e₁ p
    (fun hx => (Set.disjoint_left.mp hsep) hx ⟨(j, false), rfl⟩)).trans
      (congrArg (appendSurgeryStubEquiv n ∘ Sum.inl) (h₂ j))

/-- Two simultaneous disjoint insertions preserve a compatible colouring of all eight marks. -/
theorem twoConfigurationSurgeries_mem_colourablePairings
    {e₁ e₂ : Fin 4 × Bool ↪ Fin n × Fin 5} (p : MarkedOldConfigurations e₁)
    (h₂ : ∀ j, p.val.partner (e₂ (j, false)) = e₂ (j, true))
    (hsep : Disjoint (Set.range e₁) (Set.range e₂))
    {G : SimpleGraph (Fin n)} (hG : p.val.Realizes G) (hreg : IsFiveRegular G)
    (hd₁ : (configurationMarks e₁).Disjoint) (hd₂ : (configurationMarks e₂).Disjoint)
    {c : G.Coloring (Fin 3)} (hc₁ : (configurationMarks e₁).HasColours c)
    (hc₂ : (configurationMarks e₂).HasColours c) :
    (markedSurgeryConfigurationEquiv (liftConfigurationMarks e₂)
      (carryMarkedConfiguration p h₂ hsep)).val ∈ colourablePairings (n + 2 + 2) := by
  apply configurationSurgery_mem_colourablePairings (c := configurationSurgery_colouring hc₁)
  · exact configurationSurgery_realizes p hG hreg hd₁
  · exact map_degree _ (markedColourSurgery_fiveRegular hd₁ (mark_adjacent hG) hreg)
  · intro a b h
    apply hd₂
    apply Fin.castAdd_injective n 2
    exact h
  · intro i j
    simpa only [configurationMarks_lift, configurationSurgery_colouring_old] using hc₂ i j

/-- The vertex endpoints indexed by the labelled half-edge marks are distinct. -/
theorem configurationMarks_disjoint_iff {e : Fin 4 × Bool ↪ Fin n × Fin 5} :
    (configurationMarks e).Disjoint ↔ Function.Injective (fun a => (e a).1) := by
  let indices (a : Fin 2 × Fin 2 × Fin 2) : Fin 4 × Bool :=
    (edgeIndex a.1 a.2.1, endIndex a.2.2)
  constructor
  · intro hd a b he
    obtain ⟨i, j, k, rfl⟩ := labelledE_covered a
    obtain ⟨u, v, w, rfl⟩ := labelledE_covered b
    exact congrArg indices (hd (a₁ := (i, j, k)) (a₂ := (u, v, w)) he)
  · intro hd a b he
    have h : indices a = indices b := hd he
    have h₁ : (a.1, a.2.1) = (b.1, b.2.1) :=
      finProdFinEquiv.injective (congrArg Prod.fst h)
    have hi : a.1 = b.1 := congrArg (fun z : Fin 2 × Fin 2 => z.1) h₁
    have hj : a.2.1 = b.2.1 := congrArg (fun z : Fin 2 × Fin 2 => z.2) h₁
    have hk : a.2.2 = b.2.2 := endIndex_injective (congrArg Prod.snd h)
    exact Prod.ext hi (Prod.ext hj hk)

/-- The restored edges do not duplicate any edge remaining between old vertices. -/
def RestoredEdgesAbsent (e : Fin 4 × Bool ↪ Fin n × Fin 5) (H : SimpleGraph (Fin (n + 2))) : Prop :=
  ∀ j, ¬ H.Adj (Fin.castAdd 2 (e (j, false)).1) (Fin.castAdd 2 (e (j, true)).1)

/-- The inverse surgery preserves simplicity when the eight endpoints are distinct
and the restored edges are absent in the enlarged graph. -/
theorem inverseConfigurationSurgery_simple {e : Fin 4 × Bool ↪ Fin n × Fin 5}
    (p : MarkedOldConfigurations e) {H : SimpleGraph (Fin (n + 2))}
    (hH : (markedSurgeryConfigurationEquiv e p).val.Realizes H)
    (hd : (configurationMarks e).Disjoint) (ha : RestoredEdgesAbsent e H) :
    p.val ∈ simplePairings n := by
  let q := markedSurgeryConfigurationEquiv e p
  have hdis := configurationMarks_disjoint_iff.mp hd
  have hUnmarked (x : Fin n × Fin 5) (hx : x ∉ Set.range e) :
      q.val.mateVertex (Fin.castAdd 2 x.1) x.2 = Fin.castAdd 2 (p.val.partner x).1 :=
    congrArg Prod.fst (markedSurgeryConfigurationEquiv_apply_unused e p hx)
  have hMix (a : Fin 4 × Bool) (x : Fin n × Fin 5) (hx : x ∉ Set.range e)
      (h0 : x.1 = (e a).1) : (p.val.partner x).1 ≠ (p.val.partner (e a)).1 := by
    intro h1
    have he := hH.adjacent (Fin.castAdd 2 x.1) x.2
    change H.Adj (Fin.castAdd 2 x.1) (q.val.mateVertex (Fin.castAdd 2 x.1) x.2) at he
    rw [hUnmarked x hx, h0, h1, old_partner_marked] at he
    rcases a with ⟨j, b⟩
    cases b
    · exact ha j he
    · exact ha j (H.adj_symm he)
  apply (Pairing.mem_simplePairings_iff_incidence _).mpr
  refine ⟨?_, ?_⟩
  · intro x i he
    by_cases h : (x, i) ∈ Set.range e
    · obtain ⟨⟨j, b⟩, hb⟩ := h
      change (p.val.partner (x, i)).1 = x at he
      have he' : (p.val.partner (e (j, b))).1 = (e (j, b)).1 := by simpa only [hb] using he
      rw [old_partner_marked] at he'
      have hn := congrArg Prod.snd (hdis he')
      cases b <;> contradiction
    · have hq := hH.adjacent (Fin.castAdd 2 x) i
      change H.Adj (Fin.castAdd 2 x) (q.val.mateVertex (Fin.castAdd 2 x) i) at hq
      change (p.val.partner (x, i)).1 = x at he
      rw [hUnmarked (x, i) h, he] at hq
      exact H.irrefl hq
  · intro x i j he
    by_cases hi : (x, i) ∈ Set.range e
    · obtain ⟨a, ha'⟩ := hi
      by_cases hj : (x, j) ∈ Set.range e
      · obtain ⟨b, hb'⟩ := hj
        have hab := hdis (show (e a).1 = (e b).1 by rw [ha', hb'])
        exact congrArg Prod.snd (ha'.symm.trans (hab ▸ hb'))
      · exact (hMix a (x, j) hj (congrArg Prod.fst ha').symm
          (he.symm.trans (congrArg (Prod.fst ∘ p.val.partner) ha').symm)).elim
    · by_cases hj : (x, j) ∈ Set.range e
      · obtain ⟨b, hb'⟩ := hj
        exact (hMix b (x, i) hi (congrArg Prod.fst hb').symm
          (he.trans (congrArg (Prod.fst ∘ p.val.partner) hb').symm)).elim
      · apply (hH.bijective (Fin.castAdd 2 x)).injective
        apply Subtype.ext
        change q.val.mateVertex (Fin.castAdd 2 x) i = q.val.mateVertex (Fin.castAdd 2 x) j
        change (p.val.partner (x, i)).1 = (p.val.partner (x, j)).1 at he
        rw [hUnmarked (x, i) hi, hUnmarked (x, j) hj, he]

abbrev FourMarkedConfigurations (n : ℕ) :=
  Σ e : Fin 4 × Bool ↪ Fin n × Fin 5, MarkedOldConfigurations e

/-- The input admits a colouring with the four designated colour transitions. -/
def FourMarkedColourable (s : FourMarkedConfigurations n) : Prop :=
  ∃ G : SimpleGraph (Fin n), s.2.val.Realizes G ∧
    ∃ c : G.Coloring (Fin 3), (configurationMarks s.1).HasColours c

private theorem regular_of_realizes {p : Pairing n} {G : SimpleGraph (Fin n)} (hG : p.Realizes G) :
    IsFiveRegular G := by
  intro u
  let E := Equiv.ofBijective _ (hG.bijective u)
  exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr E.symm).trans (Nat.card_fin 5))

/-- A ready pairing whose inverse has distinct endpoints and no duplicated restored edge. -/
def GoodInverseSurgery (q : ReadyConfigurations n) : Prop :=
  let s := (surgeryReadyConfigurationEquiv n).symm q
  (configurationMarks s.1).Disjoint ∧
    ∃ H, q.val.Realizes H ∧ RestoredEdgesAbsent s.1 H

/-- Inject the uncolourable enlarged pairings with valid inverses into the
uncolourable simply realized pairings with four ordered marked edges. -/
theorem ncard_badReadyConfigurations_le (n : ℕ) :
    ({q : ReadyConfigurations n | GoodInverseSurgery q ∧ q.val ∉ colourablePairings (n + 2)}).ncard ≤
      ({s : FourMarkedConfigurations n | (configurationMarks s.1).Disjoint ∧
        s.2.val ∈ simplePairings n ∧ ¬ FourMarkedColourable s}).ncard := by
  classical
  apply Set.ncard_le_ncard_of_injOn (surgeryReadyConfigurationEquiv n).symm
  · intro q hq
    let s := (surgeryReadyConfigurationEquiv n).symm q
    have he : (markedSurgeryConfigurationEquiv s.1 s.2).val = q.val := by
      rw [← surgeryReadyConfigurationEquiv_apply]
      exact congrArg Subtype.val ((surgeryReadyConfigurationEquiv n).apply_symm_apply q)
    obtain ⟨⟨hd, H, hH, ha⟩, hbad⟩ := hq
    change (configurationMarks s.1).Disjoint ∧ s.2.val ∈ simplePairings n ∧ ¬ FourMarkedColourable s
    refine ⟨hd, inverseConfigurationSurgery_simple s.2 (he ▸ hH) hd ha, ?_⟩
    rintro ⟨G, hG, c, hc⟩
    exact hbad (he ▸ configurationSurgery_mem_colourablePairings s.2 hG (regular_of_realizes hG) hd hc)
  · exact (surgeryReadyConfigurationEquiv n).symm.injective.injOn

/-- The colour of a marked endpoint differs from that of the vertex inserted at its edge. -/
theorem configurationMarks_avoid {e : Fin 4 × Bool ↪ Fin n × Fin 5} {G : SimpleGraph (Fin n)}
    {c : G.Coloring (Fin 3)} (h : (configurationMarks e).HasColours c) (a : Fin 4 × Bool) :
    c (e a).1 ≠ surgeryNewColour (surgeryLinkStub a).1 := by
  obtain ⟨i, j, k, rfl⟩ := labelledE_covered a
  rw [link_group]
  exact h.avoid i j k

end OpenProblems.QEDE060
