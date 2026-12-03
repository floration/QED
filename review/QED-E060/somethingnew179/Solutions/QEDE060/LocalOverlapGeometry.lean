import Solutions.QEDE060.LocalEdgeEncoding

/-!
# Bounds for overlap and edge coordinates near the uniform point
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalPeakGeometry

namespace QEDE060

theorem overlap_pos_of_close {n : Overlap}
    (h : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) (p : ColourPair) : 0 < n p := by
  linarith [(abs_le.mp (h p)).1]

theorem overlap_inv_of_close {n : Overlap}
    (h : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) (p : ColourPair) :
    |(n p)⁻¹ - 9| ≤ 1 / 1000 := by
  have hp := overlap_pos_of_close h p
  have hlo : (9 - 1 / 1000 : ℝ) ≤ 1 / n p :=
    (le_div_iff₀ hp).2 (by linarith [(abs_le.mp (h p)).2])
  have hhi : 1 / n p ≤ (9 + 1 / 1000 : ℝ) :=
    (div_le_iff₀ hp).2 (by linarith [(abs_le.mp (h p)).1])
  rw [← one_div]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem edgeCoordinate_abs_of_ball {m : EdgeVector}
    (h : distanceSq m uniformEdges ≤ 1 / 10000000000) (e : Fin 18) :
    |m e - (5 / 36 : ℝ)| ≤ 1 / 100000 := by
  have hs : (m e - uniformEdges e) ^ 2 ≤ distanceSq m uniformEdges :=
    single_le_sum (fun j _ => sq_nonneg (m j - uniformEdges j)) (mem_univ e)
  exact abs_le_of_sq_le_sq (hs.trans (h.trans_eq (by norm_num))) (by norm_num)

theorem edgeCoordinate_pos_of_ball {m : EdgeVector}
    (h : distanceSq m uniformEdges ≤ 1 / 10000000000) (e : Fin 18) : 0 < m e := by
  linarith [(abs_le.mp (edgeCoordinate_abs_of_ball h e)).1]

theorem normalizedEdgeDeviation_abs_of_ball {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hm : distanceSq m uniformEdges ≤ 1 / 10000000000) (p : ColourPair) (e : Fin 18) :
    |m e / n p - (5 / 4 : ℝ)| ≤ 1 / 2500 := by
  have hp := overlap_pos_of_close hn p
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp (hn p)
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp (edgeCoordinate_abs_of_ball hm e)
  have hlo : (5 / 4 - 1 / 2500 : ℝ) ≤ m e / n p :=
    (le_div_iff₀ hp).2 (by linarith)
  have hhi : m e / n p ≤ (5 / 4 + 1 / 2500 : ℝ) :=
    (div_le_iff₀ hp).2 (by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem overlap_sum {n : Overlap} (hn : IsOverlap n) : ∑ p, n p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [hn.2.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

theorem overlapPerturbation_sum {n : Overlap} (hn : IsOverlap n) :
    ∑ v, overlapPerturbation n v = 0 := by
  change (∑ v, (n (colourPairEquiv.symm v) - (1 / 9 : ℝ))) = 0
  rw [sum_sub_distrib, colourPairEquiv.symm.sum_comp n, overlap_sum hn]
  norm_num [sum_const, nsmul_eq_mul]

theorem degreeChange_mix (x y : EdgeVector) (a b : ℝ) (v : Fin 9) :
    degreeChange (a • x + b • y) v = a * degreeChange x v + b * degreeChange y v := by
  simp only [degreeChange, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

theorem degreeChange_sub_uniform {n : Overlap} {m : EdgeVector}
    (h : ∀ v, degreeChange m v = n (decodeColourPair v)) (v : Fin 9) :
    degreeChange (m - uniformEdges) v = overlapPerturbation n v := by
  change (∑ j, (m - uniformEdges) (incident v j)) / 5 = _
  simp only [Pi.sub_apply, sum_sub_distrib, sub_div]
  change degreeChange m v - degreeChange uniformEdges v = _
  rw [h, degreeChange_uniformEdges]
  rfl

end QEDE060
