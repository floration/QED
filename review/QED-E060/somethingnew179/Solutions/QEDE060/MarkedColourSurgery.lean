import Solutions.QEDE060.Model
import Mathlib.Tactic.FinCases

/-!
# Colour extension after splitting marked edges

Each of the two new vertices replaces two marked edges by paths of length
two. The two new vertices are also joined by an edge.
-/

namespace OpenProblems.QEDE060

variable {V : Type*}

/-- Two groups of two marked edges, each with two labelled endpoints. -/
abbrev SurgeryMarks (V : Type*) := Fin 2 → Fin 2 → Fin 2 → V

def SurgeryMarks.marked (marks : SurgeryMarks V) (x y : V) : Prop :=
  ∃ i j, (x = marks i j 0 ∧ y = marks i j 1) ∨ (x = marks i j 1 ∧ y = marks i j 0)

def SurgeryMarks.touches (marks : SurgeryMarks V) (i : Fin 2) (x : V) : Prop :=
  ∃ j k, x = marks i j k

private theorem SurgeryMarks.marked_symm (marks : SurgeryMarks V) {x y : V} :
    marks.marked x y → marks.marked y x := by
  rintro ⟨i, j, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact ⟨i, j, Or.inr ⟨hy, hx⟩⟩
  · exact ⟨i, j, Or.inl ⟨hy, hx⟩⟩

/-- Split each marked edge through its group's new vertex. -/
def markedColourSurgery (G : SimpleGraph V) (marks : SurgeryMarks V) :
    SimpleGraph (V ⊕ Fin 2) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ ¬ marks.marked x y
    | .inl x, .inr i => marks.touches i x
    | .inr i, .inl x => marks.touches i x
    | .inr i, .inr j => i ≠ j
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact ⟨G.adj_symm h.1, fun h' => h.2 (marks.marked_symm h')⟩
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h.1
    · exact h rfl⟩

theorem markedColourSurgery_old_adj (G : SimpleGraph V) (marks : SurgeryMarks V) {x y : V} :
    (markedColourSurgery G marks).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x y ∧ ¬ marks.marked x y :=
  Iff.rfl

/-- A colouring extends whenever each new colour avoids its marked endpoints. -/
def markedColourSurgery_extend {G : SimpleGraph V} {α : Type*}
    (marks : SurgeryMarks V) (c : G.Coloring α) (newColour : Fin 2 → α)
    (hnew : Function.Injective newColour)
    (havoid : ∀ i j k, c (marks i j k) ≠ newColour i) :
    (markedColourSurgery G marks).Coloring α := by
  refine SimpleGraph.Coloring.mk (Sum.elim c newColour) ?_
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact c.valid h.1
    | inr i =>
      obtain ⟨j, k, rfl⟩ := h
      exact havoid i j k
  | inr i =>
    cases y with
    | inl y =>
      obtain ⟨j, k, rfl⟩ := h
      exact (havoid i j k).symm
    | inr j => exact fun he => h (hnew he)

/-- The first group receives colour 3 and the second colour 2, using zero-based indices. -/
def surgeryNewColour (i : Fin 2) : Fin 3 := if i = 0 then 2 else 1

def surgeryMarkedPartner (i : Fin 2) : Fin 3 := if i = 0 then 1 else 2

/-- The first two marks join colours 1 and 2, and the last two join 1 and 3. -/
def SurgeryMarks.HasColours {G : SimpleGraph V} (marks : SurgeryMarks V)
    (c : G.Coloring (Fin 3)) : Prop :=
  ∀ i j, (c (marks i j 0) = 0 ∧ c (marks i j 1) = surgeryMarkedPartner i) ∨
    (c (marks i j 1) = 0 ∧ c (marks i j 0) = surgeryMarkedPartner i)

private theorem surgeryNewColour_injective : Function.Injective surgeryNewColour := by decide

private theorem surgeryNewColour_ne_base : ∀ i, (0 : Fin 3) ≠ surgeryNewColour i := by decide

private theorem surgeryNewColour_ne_partner :
    ∀ i, surgeryMarkedPartner i ≠ surgeryNewColour i := by decide

theorem SurgeryMarks.HasColours.avoid {G : SimpleGraph V} {marks : SurgeryMarks V}
    {c : G.Coloring (Fin 3)} (h : marks.HasColours c) (i j k : Fin 2) :
    c (marks i j k) ≠ surgeryNewColour i := by
  have hr (k : Fin 2) (hc : c (marks i j k) = 0 ∨ c (marks i j k) = surgeryMarkedPartner i) :
      c (marks i j k) ≠ surgeryNewColour i := by
    rcases hc with h0 | hp
    · exact h0.trans_ne (surgeryNewColour_ne_base i)
    · exact hp.trans_ne (surgeryNewColour_ne_partner i)
  apply hr
  rcases h i j with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> fin_cases k
  · exact Or.inl h0
  · exact Or.inr h1
  · exact Or.inr h0
  · exact Or.inl h1

/-- Extend the specified proper colouring through the two inserted vertices. -/
def markedColourSurgery_colouring {G : SimpleGraph V} {marks : SurgeryMarks V}
    {c : G.Coloring (Fin 3)} (h : marks.HasColours c) :
    (markedColourSurgery G marks).Coloring (Fin 3) :=
  markedColourSurgery_extend marks c surgeryNewColour surgeryNewColour_injective h.avoid

@[simp] theorem markedColourSurgery_colouring_old {G : SimpleGraph V} {marks : SurgeryMarks V}
    {c : G.Coloring (Fin 3)} (h : marks.HasColours c) (v : V) :
    markedColourSurgery_colouring h (Sum.inl v) = c v := rfl

@[simp] theorem markedColourSurgery_colouring_new {G : SimpleGraph V} {marks : SurgeryMarks V}
    {c : G.Coloring (Fin 3)} (h : marks.HasColours c) (i : Fin 2) :
    markedColourSurgery_colouring h (Sum.inr i) = surgeryNewColour i := rfl

theorem markedColourSurgery_colorable {G : SimpleGraph V} {marks : SurgeryMarks V}
    {c : G.Coloring (Fin 3)} (h : marks.HasColours c) : (markedColourSurgery G marks).Colorable 3 :=
  ⟨markedColourSurgery_colouring h⟩

/-- The eight marked endpoints are distinct. -/
def SurgeryMarks.Disjoint (marks : SurgeryMarks V) : Prop :=
  Function.Injective fun a : Fin 2 × Fin 2 × Fin 2 => marks a.1 a.2.1 a.2.2

/-- Every marked pair is an edge of the old graph. -/
def SurgeryMarks.Present (marks : SurgeryMarks V) (G : SimpleGraph V) : Prop :=
  ∀ i j, G.Adj (marks i j 0) (marks i j 1)

private def opposite (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

private theorem SurgeryMarks.marked_iff (marks : SurgeryMarks V) {x y : V} :
    marks.marked x y ↔ ∃ i j k, x = marks i j k ∧ y = marks i j (opposite k) := by
  constructor
  · rintro ⟨i, j, h | h⟩
    · exact ⟨i, j, 0, h⟩
    · exact ⟨i, j, 1, h⟩
  · rintro ⟨i, j, k, hx, hy⟩
    fin_cases k
    · exact ⟨i, j, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨i, j, Or.inr ⟨hx, hy⟩⟩

private theorem SurgeryMarks.Disjoint.index_eq {marks : SurgeryMarks V} (hd : marks.Disjoint)
    {i j k a b c : Fin 2} (he : marks i j k = marks a b c) :
    i = a ∧ j = b ∧ k = c := by
  have h : (i, j, k) = (a, b, c) := hd he
  simpa only [Prod.mk.injEq] using h

private theorem SurgeryMarks.Disjoint.marked_at {marks : SurgeryMarks V} (hd : marks.Disjoint)
    (i j k : Fin 2) (y : V) :
    marks.marked (marks i j k) y ↔ y = marks i j (opposite k) := by
  rw [marks.marked_iff]
  constructor
  · rintro ⟨a, b, c, he, hy⟩
    obtain ⟨rfl, rfl, rfl⟩ := hd.index_eq he
    exact hy
  · exact fun he => ⟨i, j, k, rfl, he⟩

private theorem SurgeryMarks.Disjoint.touches_at {marks : SurgeryMarks V} (hd : marks.Disjoint)
    (i j k a : Fin 2) : marks.touches a (marks i j k) ↔ a = i := by
  constructor
  · rintro ⟨b, c, he⟩
    exact (hd.index_eq he).1.symm
  · rintro rfl
    exact ⟨j, k, rfl⟩

/-- The surgery preserves the degree of every old vertex of a finite graph. -/
theorem markedColourSurgery_old_degree [Finite V] {G : SimpleGraph V} {marks : SurgeryMarks V}
    (hd : marks.Disjoint) (he : marks.Present G) (x : V) :
    ((markedColourSurgery G marks).neighborSet (Sum.inl x)).ncard = (G.neighborSet x).ncard := by
  by_cases hx : ∃ i, marks.touches i x
  · obtain ⟨i, j, k, rfl⟩ := hx
    let y := marks i j (opposite k)
    let s := G.neighborSet (marks i j k) \ {y}
    have hset : (markedColourSurgery G marks).neighborSet (Sum.inl (marks i j k)) =
        insert (Sum.inr i) (Sum.inl '' s) := by
      ext v
      cases v with
      | inl v =>
        simp [SimpleGraph.neighborSet, markedColourSurgery, hd.marked_at, s, y]
      | inr a =>
        simp [SimpleGraph.neighborSet, markedColourSurgery, hd.touches_at]
    have hinr : (Sum.inr i : V ⊕ Fin 2) ∉ Sum.inl '' s := by simp
    have hy : y ∈ G.neighborSet (marks i j k) := by
      fin_cases k
      · exact he i j
      · exact (he i j).symm
    have hys : y ∉ s := by simp [s]
    rw [hset, Set.ncard_insert_of_notMem hinr,
      Set.ncard_image_of_injective _ Sum.inl_injective,
      ← Set.ncard_insert_of_notMem hys]
    simp only [s, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy]
  · have hm (v : V) : ¬ marks.marked x v := by
      intro h
      obtain ⟨i, j, k, h, _⟩ := marks.marked_iff.mp h
      exact hx ⟨i, j, k, h⟩
    have hset : (markedColourSurgery G marks).neighborSet (Sum.inl x) =
        Sum.inl '' G.neighborSet x := by
      ext v
      cases v with
      | inl v => simp [SimpleGraph.neighborSet, markedColourSurgery, hm]
      | inr i =>
        have hi : ¬ marks.touches i x := fun h => hx ⟨i, h⟩
        simp [SimpleGraph.neighborSet, markedColourSurgery, hi]
    rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Each inserted vertex has four old neighbours and the other inserted vertex. -/
theorem markedColourSurgery_new_degree {G : SimpleGraph V} {marks : SurgeryMarks V}
    (hd : marks.Disjoint) (i : Fin 2) :
    ((markedColourSurgery G marks).neighborSet (Sum.inr i)).ncard = 5 := by
  let f (a : Fin 2 × Fin 2) : V ⊕ Fin 2 := Sum.inl (marks i a.1 a.2)
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨_, h₁, h₂⟩ := hd.index_eq (Sum.inl_injective h)
    exact Prod.ext h₁ h₂
  have hOpp : ∀ a b : Fin 2, a ≠ b ↔ b = opposite a := by decide
  have hset : (markedColourSurgery G marks).neighborSet (Sum.inr i) =
      insert (Sum.inr (opposite i)) (Set.range f) := by
    ext v
    cases v with
    | inl v =>
      simp [SimpleGraph.neighborSet, markedColourSurgery, SurgeryMarks.touches, f,
        Prod.exists, eq_comm]
    | inr a =>
      simp [SimpleGraph.neighborSet, markedColourSurgery, hOpp, f]
  have hnot : (Sum.inr (opposite i) : V ⊕ Fin 2) ∉ Set.range f := by simp [f]
  have hfinite : (Set.range f).Finite := Set.finite_range f
  rw [hset, Set.ncard_insert_of_notMem hnot hfinite, Set.ncard_range_of_injective hf]
  norm_num [Nat.card_eq_fintype_card]

theorem markedColourSurgery_fiveRegular [Finite V] {G : SimpleGraph V} {marks : SurgeryMarks V}
    (hd : marks.Disjoint) (he : marks.Present G) (hG : ∀ x, (G.neighborSet x).ncard = 5) :
    ∀ x, ((markedColourSurgery G marks).neighborSet x).ncard = 5 := by
  intro x
  cases x with
  | inl x => exact (markedColourSurgery_old_degree hd he x).trans (hG x)
  | inr i => exact markedColourSurgery_new_degree hd i

end OpenProblems.QEDE060
