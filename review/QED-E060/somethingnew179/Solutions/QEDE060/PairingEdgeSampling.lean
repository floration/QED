import Solutions.QEDE060.MarkedEdgeSampling
import Solutions.QEDE060.Pairings
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sampling edges of a five-regular pairing

One representative of each paired pair of half-edges gives an edge population
of size (5n/2). At most five edges use a vertex and at most ten share a
vertex with a given edge, even when the pairing has loops or multiple edges.
-/

open Finset

namespace OpenProblems.QEDE060.MarkedEdgeSampling

variable {n : ℕ}

abbrev HalfEdge (n : ℕ) := Fin n × Fin 5

def halfEdgeKey (a : HalfEdge n) : ℕ := 5 * a.1.val + a.2.val

private theorem halfEdgeKey_injective : Function.Injective (halfEdgeKey (n := n)) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  change 5 * v.val + i.val = 5 * w.val + j.val at h
  have hi := i.isLt
  have hj := j.isLt
  have hv : v = w := Fin.ext (by omega)
  have hj' : i = j := Fin.ext (by subst w; omega)
  exact Prod.ext hv hj'

abbrev Edge (p : Pairing n) := {a : HalfEdge n // halfEdgeKey a < halfEdgeKey (p.partner a)}

private theorem partner_key_ne (p : Pairing n) (a : HalfEdge n) :
    halfEdgeKey (p.partner a) ≠ halfEdgeKey a :=
  fun h => p.no_fixed a (halfEdgeKey_injective h)

/-- The edge whose representative is the earlier of the two half-edges. -/
def edgeOf (p : Pairing n) (a : HalfEdge n) : Edge p :=
  if h : halfEdgeKey a < halfEdgeKey (p.partner a) then ⟨a, h⟩ else
    ⟨p.partner a, by
      rw [p.involutive]
      exact lt_of_le_of_ne (Nat.le_of_not_gt h) (partner_key_ne p a)⟩

def endpoint {p : Pairing n} (e : Edge p) (b : Bool) : HalfEdge n :=
  if b then p.partner e.val else e.val

@[simp] theorem endpoint_false {p : Pairing n} (e : Edge p) : endpoint e false = e.val := rfl
@[simp] theorem endpoint_true {p : Pairing n} (e : Edge p) : endpoint e true = p.partner e.val := rfl

theorem edgeOf_partner (p : Pairing n) (a : HalfEdge n) :
    edgeOf p (p.partner a) = edgeOf p a := by
  apply Subtype.ext
  by_cases h : halfEdgeKey a < halfEdgeKey (p.partner a)
  · have h' := not_lt_of_gt h
    simp [edgeOf, p.involutive a, h, h']
  · have h' : halfEdgeKey (p.partner a) < halfEdgeKey a :=
      lt_of_le_of_ne (Nat.le_of_not_gt h) (partner_key_ne p a)
    simp [edgeOf, p.involutive a, h, h']

@[simp] theorem edgeOf_endpoint {p : Pairing n} (e : Edge p) (b : Bool) :
    edgeOf p (endpoint e b) = e := by
  have he : edgeOf p e.val = e := Subtype.ext (by simp [edgeOf, e.property])
  cases b
  · exact he
  · rw [endpoint_true, edgeOf_partner, he]

theorem partner_endpoint {p : Pairing n} (e : Edge p) (b : Bool) :
    p.partner (endpoint e b) = endpoint e (!b) := by
  cases b <;> simp [endpoint, p.involutive e.val]

private theorem endpoint_bijective (p : Pairing n) :
    Function.Bijective (fun z : Edge p × Bool => endpoint z.1 z.2) := by
  constructor
  · rintro ⟨e,b⟩ ⟨f,c⟩ h
    have h' : endpoint e b = endpoint f c := h
    have he : e = f := by simpa only [edgeOf_endpoint] using congrArg (edgeOf p) h'
    subst f
    refine Prod.ext rfl ?_
    cases b <;> cases c
    · rfl
    · exact (p.no_fixed e.val h'.symm).elim
    · exact (p.no_fixed e.val h').elim
    · rfl
  · intro a
    by_cases h : halfEdgeKey a < halfEdgeKey (p.partner a)
    · exact ⟨(edgeOf p a, false), by simp [edgeOf, h]⟩
    · exact ⟨(edgeOf p a, true), by simp [edgeOf, h, p.involutive a]⟩

/-- Each paired edge has two half-edges, with the representative at `false`. -/
noncomputable def endpointEquiv (p : Pairing n) : Edge p × Bool ≃ HalfEdge n :=
  Equiv.ofBijective (fun z => endpoint z.1 z.2) (endpoint_bijective p)


theorem endpoint_direction_exists (p : Pairing n) (x : HalfEdge n) :
    ∃ b : Bool, endpoint (edgeOf p x) b = x := by
  obtain ⟨⟨e,b⟩, h⟩ := (endpointEquiv p).surjective x
  have hh : endpoint e b = x := h
  have he : e = edgeOf p x := by simpa using congrArg (edgeOf p) hh
  exact ⟨b, he ▸ hh⟩

theorem twice_card_edge (p : Pairing n) : 2 * Fintype.card (Edge p) = 5 * n := by
  have h := Fintype.card_congr (endpointEquiv p)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

theorem card_edge_mulSix {m : ℕ} (p : Pairing (6 * m)) : Fintype.card (Edge p) = 15 * m := by
  have h := twice_card_edge p
  omega

noncomputable def incidentAt (p : Pairing n) (v : Fin n) : Finset (Edge p) := by
  classical
  exact univ.image fun i : Fin 5 => edgeOf p (v, i)

private theorem incidentAt_card_le (p : Pairing n) (v : Fin n) : (incidentAt p v).card ≤ 5 := by
  classical
  unfold incidentAt
  exact card_image_le.trans_eq (by simp)

theorem mem_incidentAt {p : Pairing n} {v : Fin n} {e : Edge p} :
    e ∈ incidentAt p v ↔ ∃ b : Bool, (endpoint e b).1 = v := by
  classical
  unfold incidentAt
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨⟨f,b⟩, hh⟩ := (endpointEquiv p).surjective (v,i)
    have h' : endpoint f b = (v,i) := hh
    have he : f = edgeOf p (v,i) := by simpa using congrArg (edgeOf p) h'
    exact ⟨b, he ▸ congrArg Prod.fst h'⟩
  · rintro ⟨b, hb⟩
    refine mem_image.mpr ⟨(endpoint e b).2, mem_univ _, ?_⟩
    rw [← hb]
    exact edgeOf_endpoint e b

/-- Edges sharing a vertex, whether or not they share a paired half-edge. -/
def ShareVertex {p : Pairing n} (e f : Edge p) : Prop :=
  ∃ a b : Bool, (endpoint e a).1 = (endpoint f b).1

def Touches {p : Pairing n} (S : Finset (Fin n)) (e : Edge p) : Prop :=
  ∃ b : Bool, (endpoint e b).1 ∈ S

theorem shareVertex_card_le {p : Pairing n} (e : Edge p) :
    Nat.card {f // ShareVertex e f} ≤ 10 := by
  classical
  let U := incidentAt p (endpoint e false).1 ∪ incidentAt p (endpoint e true).1
  have he (f : Edge p) : f ∈ U ↔ ShareVertex e f := by
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨b, hb⟩ := mem_incidentAt.mp h
        exact ⟨false,b,hb.symm⟩
      · obtain ⟨b, hb⟩ := mem_incidentAt.mp h
        exact ⟨true,b,hb.symm⟩
    · rintro ⟨a,b,h⟩
      cases a
      · exact mem_union_left _ (mem_incidentAt.mpr ⟨b,h.symm⟩)
      · exact mem_union_right _ (mem_incidentAt.mpr ⟨b,h.symm⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype U he]
  exact (card_union_le _ _).trans (Nat.add_le_add (incidentAt_card_le _ _) (incidentAt_card_le _ _))

theorem touches_card_le {p : Pairing n} (S : Finset (Fin n)) :
    Nat.card {e : Edge p // Touches S e} ≤ 5 * S.card := by
  classical
  let U := S.biUnion (incidentAt p)
  have he (e : Edge p) : e ∈ U ↔ Touches S e := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp h
      obtain ⟨b,hb⟩ := mem_incidentAt.mp he
      exact ⟨b,hb ▸ hv⟩
    · rintro ⟨b,hb⟩
      exact mem_biUnion.mpr ⟨_,hb,mem_incidentAt.mpr ⟨b,rfl⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype U he, Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun v _ => incidentAt_card_le p v)


/-- Uniform probability error at any positive order, expressed using the
number of paired edges. -/
theorem pairing_probability_restriction_error_of_pos {j : ℕ} (hn : 0 < n) (p : Pairing n)
    (S : Finset (Fin n)) (P : Sample j (Edge p) → Prop) :
    let err := probability P - probability (fun f => P f ∧ ¬Bad (Touches S) ShareVertex f)
    0 ≤ err ∧ err ≤ ((j * (5 * S.card) + j^2 * 10 : ℕ) : ℝ) / Fintype.card (Edge p) := by
  have hp : 0 < Fintype.card (Edge p) := by have := twice_card_edge p; omega
  exact probability_restriction_error P (Touches (p := p) S) ShareVertex hp
    (touches_card_le (p := p) S) shareVertex_card_le

/-- Discarding intersecting or forbidden marks changes any prescribed-type
probability by at most the displayed uniform error. -/
theorem pairing_probability_restriction_error {m j : ℕ} (hm : 0 < m) (p : Pairing (6 * m))
    (S : Finset (Fin (6 * m))) (P : Sample j (Edge p) → Prop) :
    let err := probability P - probability (fun f => P f ∧ ¬Bad (Touches S) ShareVertex f)
    0 ≤ err ∧ err ≤ ((j * (5 * S.card) + j^2 * 10 : ℕ) : ℝ) / (15 * m : ℕ) := by
  simpa only [card_edge_mulSix] using
    pairing_probability_restriction_error_of_pos (show 0 < 6*m by omega) p S P

/-- When all selected edges have distinct endpoint vertices, the sampling
restriction makes the entire ordered array of endpoint vertices injective. -/
theorem endpoint_vertices_injective {p : Pairing n} {j : ℕ} {f : Sample j (Edge p)}
    {S : Finset (Fin n)} (hGood : ¬Bad (Touches S) ShareVertex f)
    (hloop : ∀ i, (endpoint (f i) false).1 ≠ (endpoint (f i) true).1) :
    Function.Injective (fun z : Fin j × Bool => (endpoint (f z.1) z.2).1) := by
  rintro ⟨i,b⟩ ⟨k,c⟩ he
  have he' : (endpoint (f i) b).1 = (endpoint (f k) c).1 := he
  have h : i = k := by
    by_contra hik
    exact hGood (Or.inr ⟨i,k,hik,b,c,he'⟩)
  subst k
  refine Prod.ext rfl ?_
  cases b <;> cases c
  · rfl
  · exact (hloop i he').elim
  · exact (hloop i he'.symm).elim
  · rfl

end OpenProblems.QEDE060.MarkedEdgeSampling
