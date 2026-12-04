import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex checks for overlap envelopes

The global certificate uses affine upper bounds plus the convex overlap
entropy. This file proves the vertex rule used to check those bounds.
-/

namespace QEDE060

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An affine bound plus the overlap-entropy term from the maximum hypothesis. -/
noncomputable def overlapEnvelope (a n : ι → ℝ) : ℝ :=
  ∑ i, (n i * a i + (3 / 2 : ℝ) * (n i * Real.log (n i)))

theorem overlapEnvelope_le_average (a : ι → ℝ) (v : κ → ι → ℝ) (w : κ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) (hv : ∀ j i, 0 ≤ v j i) :
    overlapEnvelope a (fun i => ∑ j, w j * v j i) ≤
      ∑ j, w j * overlapEnvelope a (v j) := by
  have jensen (i : ι) :
      (∑ j, w j * v j i) * Real.log (∑ j, w j * v j i) ≤
        ∑ j, w j * (v j i * Real.log (v j i)) := by
    simpa only [smul_eq_mul] using
      Real.convexOn_mul_log.map_sum_le (t := (univ : Finset κ))
        (w := w) (p := fun j => v j i) (fun j _ => hw j) hw₁ (fun j _ => hv j i)
  unfold overlapEnvelope
  calc
    _ ≤ ∑ i, ∑ j, w j * (v j i * a i + (3 / 2 : ℝ) * (v j i * Real.log (v j i))) := by
      apply sum_le_sum
      intro i _
      have hlinear : (∑ j, w j * (v j i * a i)) = (∑ j, w j * v j i) * a i := by
        rw [sum_mul]
        simp only [mul_assoc]
      have hentropy : (∑ j, w j * ((3 / 2 : ℝ) * (v j i * Real.log (v j i)))) =
          (3 / 2 : ℝ) * ∑ j, w j * (v j i * Real.log (v j i)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp only [mul_add, sum_add_distrib, hlinear, hentropy]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (jensen i) (by norm_num : 0 ≤ (3 / 2 : ℝ)))
    _ = _ := by
      rw [sum_comm]
      simp only [mul_sum]

theorem overlapEnvelope_lt_of_vertices (a : ι → ℝ) (v : κ → ι → ℝ) (w : κ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) (hv : ∀ j i, 0 ≤ v j i)
    {target : ℝ} (h : ∀ j, overlapEnvelope a (v j) < target) :
    overlapEnvelope a (fun i => ∑ j, w j * v j i) < target := by
  apply (overlapEnvelope_le_average a v w hw hw₁ hv).trans_lt
  have hex : ∃ j, 0 < w j := by
    by_contra! hzero
    have hs : ∑ j, w j ≤ 0 := Finset.sum_nonpos (fun j _ => hzero j)
    linarith
  obtain ⟨j, hj⟩ := hex
  calc
    _ < ∑ j, w j * target := by
      exact Finset.sum_lt_sum
        (fun k _ => mul_le_mul_of_nonneg_left (h k).le (hw k))
        ⟨j, mem_univ j, mul_lt_mul_of_pos_left (h j) hj⟩
    _ = target := by rw [← sum_mul, hw₁, one_mul]

/-- Replacing one edge by its two halves preserves the covered overlap region. -/
theorem convexHull_bisect_edge {ι : Type*} (s : Set (ι → ℝ)) (hs : s.Nonempty)
    (a b : ι → ℝ) :
    convexHull ℝ (s ∪ {a, b}) =
      convexHull ℝ (s ∪ {a, midpoint ℝ a b}) ∪ convexHull ℝ (s ∪ {midpoint ℝ a b, b}) := by
  have hmid : midpoint ℝ a b ∈ segment ℝ a b := midpoint_mem_segment a b
  have hseg : segment ℝ a b = segment ℝ a (midpoint ℝ a b) ∪ segment ℝ (midpoint ℝ a b) b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
      by_cases h : q ≤ 1 / 2
      · refine Or.inl ⟨1 - 2 * q, 2 * q, by linarith, by linarith, by ring, ?_⟩
        funext i
        change (1 - 2 * q) * a i + (2 * q) * (midpoint ℝ a b) i = p * a i + q * b i
        rw [show p = 1 - q by linarith]
        rw [midpoint_eq_smul_add]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv]
        ring
      · refine Or.inr ⟨2 * p, 1 - 2 * p, by linarith, by linarith, by ring, ?_⟩
        funext i
        change (2 * p) * (midpoint ℝ a b) i + (1 - 2 * p) * b i = p * a i + q * b i
        rw [show q = 1 - p by linarith]
        rw [midpoint_eq_smul_add]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv]
        ring
    · exact Set.union_subset
        ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) hmid)
        ((convex_segment a b).segment_subset hmid (right_mem_segment ℝ a b))
  simp only [convexHull_union hs (Set.insert_nonempty _ _), convexHull_pair]
  rw [← convexJoin_union_right, ← hseg]

omit [Fintype κ] in
/-- The edge inequalities combine into an overlap bound by symmetry of the masses. -/
theorem sum_edge_tangents_le (m b : ι → ι → ℝ) (n y : ι → ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (hsymm : ∀ i j, m i j = m j i)
    (hmass : ∀ i, ∑ j, m i j = 5 * n i)
    (hcost : ∀ i j, 0 < m i j → b i j + b j i ≤ y i + y j) :
    (∑ i, ∑ j, m i j * b i j) ≤ 5 * ∑ i, n i * y i := by
  have symm_sum (a : ι → ι → ℝ) :
      (∑ i, ∑ j, m i j * a j i) = ∑ i, ∑ j, m i j * a i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm j i]
  have hsum : (∑ i, ∑ j, m i j * (b i j + b j i)) ≤
      ∑ i, ∑ j, m i j * (y i + y j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (hm i j).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hcost i j hp) hp.le
  have rows : (∑ i, ∑ j, m i j * y i) = 5 * ∑ i, n i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, hmass, mul_assoc]
  simp only [mul_add, sum_add_distrib] at hsum
  rw [symm_sum b, symm_sum (fun i _ => y i), rows] at hsum
  linarith

end QEDE060
