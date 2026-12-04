import Solutions.QEDE060.OverlapEnvelope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card

/-!
# Soundness of the simplex cover

The covering certificate records edge bisections and one witness at each
terminal cell. The semantics of witnesses are supplied by the two leaf checks.
-/

open Finset

namespace QEDE060

variable {ι W : Type*}

abbrev Cell (ι : Type*) := Fin 5 → ι → ℝ

def cellHull (v : Cell ι) : Set (ι → ℝ) := convexHull ℝ (Set.range v)

noncomputable def bisectedCell (v : Cell ι) (i j : Fin 5) : Cell ι :=
  Function.update v i (midpoint ℝ (v i) (v j))

private theorem range_update_vertex (v : Cell ι) {i j : Fin 5} (h : i ≠ j) (c : ι → ℝ) :
    Set.range (Function.update v i c) =
      (v '' {k | k ≠ i ∧ k ≠ j}) ∪ {c, v j} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hki : k = i
    · subst k
      simp
    · rw [Function.update_of_ne hki]
      by_cases hkj : k = j
      · subst k
        simp
      · exact Or.inl ⟨k, ⟨hki, hkj⟩, rfl⟩
  · rintro (⟨k, ⟨hki, _⟩, rfl⟩ | he)
    · exact ⟨k, Function.update_of_ne hki _ _⟩
    · rcases (show x = c ∨ x = v j by simpa using he) with rfl | rfl
      · exact ⟨i, by simp⟩
      · exact ⟨j, Function.update_of_ne h.symm _ _⟩

/-- The two cells obtained by bisecting an edge cover the parent cell. -/
theorem cellHull_bisect (v : Cell ι) {i j : Fin 5} (hij : i ≠ j) :
    cellHull v = cellHull (bisectedCell v i j) ∪ cellHull (bisectedCell v j i) := by
  let s := v '' {k | k ≠ i ∧ k ≠ j}
  have hs : s.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, j} : Finset (Fin 5))) (t := univ) (by simp [hij])
    have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
    exact ⟨v k, k, hk', rfl⟩
  have hv : Function.update v i (v i) = v := by simp
  have hv' : Set.range v = s ∪ {v i, v j} := by
    simpa only [hv] using range_update_vertex v hij (v i)
  unfold cellHull bisectedCell
  rw [range_update_vertex v hij, range_update_vertex v hij.symm, hv']
  rw [midpoint_comm (R := ℝ) (v j) (v i)]
  have hset : (v '' {k | k ≠ j ∧ k ≠ i}) = s := by simp [s, and_comm]
  rw [hset, convexHull_bisect_edge s hs]
  rw [Set.union_comm]
  congr 2
  exact congrArg (s ∪ ·) (Set.pair_comm _ _)

/-- Traversal order is explicit so that either binary serialization order can be used. -/
inductive CoverTree (W : Type*) where
  | leaf (witness : W)
  | split (i j : Fin 5) (left right : CoverTree W)

def CoverTree.Valid (leafCheck : W → Cell ι → Prop) : CoverTree W → Cell ι → Prop
  | .leaf w, v => leafCheck w v
  | .split i j l r, v =>
      i ≠ j ∧ l.Valid leafCheck (bisectedCell v i j) ∧ r.Valid leafCheck (bisectedCell v j i)

/-- A leaf proof lifted through a valid cover gives the result on the root simplex. -/
theorem CoverTree.sound {leafCheck : W → Cell ι → Prop} {P : (ι → ℝ) → Prop}
    (check : ∀ w v, leafCheck w v → ∀ x ∈ cellHull v, P x)
    {tree : CoverTree W} {v : Cell ι} (h : tree.Valid leafCheck v) : ∀ x ∈ cellHull v, P x := by
  induction tree generalizing v with
  | leaf w => exact check w v h
  | split i j l r ihl ihr =>
    obtain ⟨hij, hl, hr⟩ := h
    intro x hx
    rw [cellHull_bisect v hij] at hx
    exact hx.elim (ihl hl x) (ihr hr x)

variable [Fintype ι]

/-- Strict envelope checks at all vertices extend to their entire convex hull. -/
theorem overlapEnvelope_lt_on_cell {a : ι → ℝ} {v : Cell ι} {target : ℝ}
    (hv : ∀ j i, 0 ≤ v j i) (ht : ∀ j, overlapEnvelope a (v j) < target)
    {x : ι → ℝ} (hx : x ∈ cellHull v) : overlapEnvelope a x < target := by
  obtain ⟨κ, _, w, z, hw, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hpoint : (∑ i, w i • z i) = fun j => ∑ i, w i * z i j := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpoint]
  exact overlapEnvelope_lt_of_vertices a z w hw hw₁
    (fun j i => by obtain ⟨k, hk⟩ := hz j; rw [← hk]; exact hv k i)
    (fun j => by obtain ⟨k, hk⟩ := hz j; rw [← hk]; exact ht k)

end QEDE060
