import Solutions.QEDE060.OverlapSimplex

/-!
# Sorting the overlap weights

A colour permutation in each coordinate, with optional transposition,
realizes each independent reordering of the two parity classes.
-/

open Finset

namespace QEDE060

structure ColourAction where
  row : Fin 6
  column : Fin 6
  transpose : Bool

def ColourAction.apply (a : ColourAction) (p : ColourPair) : ColourPair :=
  if a.transpose then (permutationTable a.row p.2, permutationTable a.column p.1)
  else (permutationTable a.row p.1, permutationTable a.column p.2)

theorem ColourAction.isOverlap_of_comp (a : ColourAction) {x : Overlap}
    (h : IsOverlap (x ∘ a.apply)) : IsOverlap x := by
  let r := colourPermutation a.row
  let c := colourPermutation a.column
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := r.surjective p.1
    obtain ⟨j, hj⟩ := c.surjective p.2
    change permutationTable a.row i = p.1 at hi
    change permutationTable a.column j = p.2 at hj
    rcases hb : a.transpose with _ | _
    · simpa [Function.comp_def, ColourAction.apply, hb, hi, hj] using h.1 (i, j)
    · simpa [Function.comp_def, ColourAction.apply, hb, hi, hj] using h.1 (j, i)
  · intro i
    obtain ⟨k, hk⟩ := r.surjective i
    change permutationTable a.row k = i at hk
    rw [← Equiv.sum_comp c (fun j => x (i, j))]
    rcases hb : a.transpose with _ | _
    · simpa [Function.comp_def, ColourAction.apply, hb, hk, c, colourPermutation] using h.2.1 k
    · simpa [Function.comp_def, ColourAction.apply, hb, hk, c, colourPermutation] using h.2.2 k
  · intro j
    obtain ⟨k, hk⟩ := c.surjective j
    change permutationTable a.column k = j at hk
    rw [← Equiv.sum_comp r (fun i => x (i, j))]
    rcases hb : a.transpose with _ | _
    · simpa [Function.comp_def, ColourAction.apply, hb, hk, r, colourPermutation] using h.2.2 k
    · simpa [Function.comp_def, ColourAction.apply, hb, hk, r, colourPermutation] using h.2.1 k

private def evenIndex (i : Fin 3) : Fin 6 := ![0, 3, 4] i
private def oddIndex (i : Fin 3) : Fin 6 := ![1, 2, 5] i

private def reorderedIndex (e o : Fin 6) (k : Fin 6) : Fin 6 :=
  match k.val with
  | 0 => evenIndex (permutationTable e 0)
  | 1 => oddIndex (permutationTable o 0)
  | 2 => oddIndex (permutationTable o 1)
  | 3 => evenIndex (permutationTable e 1)
  | 4 => evenIndex (permutationTable e 2)
  | _ => oddIndex (permutationTable o 2)

private theorem reorder_bijective : ∀ e o, Function.Bijective (reorderedIndex e o) := by decide

private noncomputable def reorderEquiv (e o : Fin 6) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (reorderedIndex e o) (reorder_bijective e o)

private def actionTable : Fin 6 → Fin 6 → ColourAction :=
  ![![⟨0, 0, false⟩, ⟨1, 1, true⟩, ⟨5, 5, true⟩, ⟨3, 3, false⟩, ⟨4, 4, false⟩, ⟨2, 2, true⟩],
    ![⟨0, 0, true⟩, ⟨1, 1, false⟩, ⟨5, 5, false⟩, ⟨3, 3, true⟩, ⟨4, 4, true⟩, ⟨2, 2, false⟩],
    ![⟨3, 4, true⟩, ⟨2, 5, false⟩, ⟨1, 2, false⟩, ⟨4, 0, true⟩, ⟨0, 3, true⟩, ⟨5, 1, false⟩],
    ![⟨4, 3, false⟩, ⟨5, 2, true⟩, ⟨2, 1, true⟩, ⟨0, 4, false⟩, ⟨3, 0, false⟩, ⟨1, 5, true⟩],
    ![⟨3, 4, false⟩, ⟨2, 5, true⟩, ⟨1, 2, true⟩, ⟨4, 0, false⟩, ⟨0, 3, false⟩, ⟨5, 1, true⟩],
    ![⟨4, 3, true⟩, ⟨5, 2, false⟩, ⟨2, 1, false⟩, ⟨0, 4, true⟩, ⟨3, 0, true⟩, ⟨1, 5, false⟩]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem actionTable_correct : ∀ (e o k : Fin 6) (p : ColourPair),
    (permutationTable k ((actionTable e o).apply p).1 = ((actionTable e o).apply p).2) ↔
      permutationTable (reorderedIndex e o k) p.1 = p.2 := by decide

private theorem overlapMixture_reordered (w : Fin 6 → ℝ) (e o : Fin 6) (p : ColourPair) :
    overlapMixture (w ∘ reorderEquiv e o) ((actionTable e o).apply p) = overlapMixture w p := by
  have hvertex (k : Fin 6) : permutationOverlap k ((actionTable e o).apply p) =
      permutationOverlap (reorderEquiv e o k) p := by
    simp only [permutationOverlap, reorderEquiv, Equiv.ofBijective_apply, actionTable_correct]
  simp only [overlapMixture, hvertex, Function.comp_apply]
  exact (reorderEquiv e o).sum_comp (fun k => w k * permutationOverlap k p)

private theorem sort_three (w : Fin 3 → ℝ) : ∃ k : Fin 6,
    w (permutationTable k 0) ≤ w (permutationTable k 1) ∧
      w (permutationTable k 1) ≤ w (permutationTable k 2) := by
  by_cases hab : w 0 ≤ w 1
  · by_cases hbc : w 1 ≤ w 2
    · exact ⟨0, hab, hbc⟩
    · by_cases hac : w 0 ≤ w 2
      · exact ⟨1, hac, le_of_not_ge hbc⟩
      · exact ⟨4, le_of_not_ge hac, hab⟩
  · by_cases hac : w 0 ≤ w 2
    · exact ⟨2, le_of_not_ge hab, hac⟩
    · by_cases hbc : w 1 ≤ w 2
      · exact ⟨3, hbc, le_of_not_ge hac⟩
      · exact ⟨5, le_of_not_ge hbc, le_of_not_ge hab⟩

/-- Every overlap can be taken into the certificate's initial cell by a colour action. -/
theorem isOverlap_has_sorted_representative {n : Overlap} (hn : IsOverlap n) :
    ∃ a : ColourAction, ∃ m ∈ cellHull sortedOverlapCell, m ∘ a.apply = n := by
  obtain ⟨w, hw, htotal, hm, hzero⟩ := isOverlap_has_reduced_weights hn
  obtain ⟨e, he₀, he₁⟩ := sort_three (w ∘ evenIndex)
  obtain ⟨o, ho₀, ho₁⟩ := sort_three (w ∘ oddIndex)
  let u := w ∘ reorderEquiv e o
  have hu : ∀ k, 0 ≤ u k := fun k => hw _
  have hu₀₃ : u 0 ≤ u 3 := he₀
  have hu₃₄ : u 3 ≤ u 4 := he₁
  have hmin (i : Fin 3) : u 0 ≤ w (evenIndex i) := by
    obtain ⟨j, hj⟩ := (colourPermutation e).surjective i
    change permutationTable e j = i at hj
    rw [← hj]
    fin_cases j
    · exact le_rfl
    · exact hu₀₃
    · exact hu₀₃.trans hu₃₄
  have hu₀ : u 0 = 0 := by
    apply le_antisymm _ (hu 0)
    rcases hzero with h | h | h
    · exact (hmin 0).trans_eq h
    · exact (hmin 1).trans_eq h
    · exact (hmin 2).trans_eq h
  have husum : ∑ k, u k = 1 := ((reorderEquiv e o).sum_comp w).trans htotal
  refine ⟨actionTable e o, overlapMixture u,
    sorted_weights_mem_cell u hu₀ (hu 3) hu₃₄ (hu 1) ho₀ ho₁ husum, ?_⟩
  funext p
  exact (overlapMixture_reordered w e o p).trans (congrFun hm p)

end QEDE060
