import Solutions.QEDE060.LocalEntropyAssembly

/-!
# Upper bound in the uniform edge ball
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalPeakGeometry QEDE060.LocalSpectrumLaw QEDE060.LocalPeakQuantitative

namespace QEDE060

noncomputable def localUpperWeights (n : Overlap) (m : EdgeVector) : FactorRows :=
  fun p i => (rowsOfEdges m p i / n p) / (localReference (edgeMeanDeviation n m p) i) ^ 2

theorem localUpperWeights_pos {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hm : distanceSq m uniformEdges ≤ 1 / 10000000000) (p : ColourPair) (i : Fin 4) :
    0 < localUpperWeights n m p i :=
  div_pos (div_pos (edgeCoordinate_pos_of_ball hm _) (hn p)) (pow_pos (localReference_pos _ _) _)

private noncomputable def localGibbsRow (δ : RowVector) : ℝ :=
  Real.log (partition (localReference δ)) -
    (∑ i, ((5 / 4 : ℝ) + δ i) * Real.log (localReference δ i)) +
    (1 / 2 : ℝ) * (∑ i, ((5 / 4 : ℝ) + δ i) * Real.log ((5 / 4 : ℝ) + δ i))

private theorem localGibbsRow_sub_uniform_le (δ : RowVector) (hs : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    localGibbsRow δ - logFactor uniformSpectrumProbability ≤
      -(99 / 199 : ℝ) * inverseQuadratic δ + rowNormSq δ / (4 * (5 / 4 - 1 / 2500)) := by
  unfold localGibbsRow
  rw [logFactor_uniform_eq]
  linarith only [gibbsReference_row_bound δ hs hδ, (rowEntropy_bounds δ hs hδ).2]

theorem localRowsEnvelope_upper {n : Overlap} {m : EdgeVector}
    (ho : IsOverlap n) (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hball : distanceSq m uniformEdges ≤ 1 / 10000000000) :
    regularizedRowsEnvelope n (localUpperWeights n m) 0 (rowsOfEdges m) ≤
      uniformLogValue + upperCorrection (m - uniformEdges) (fun v => n (decodeColourPair v)) := by
  have hn := overlap_pos_of_close hclose
  have hm (p : ColourPair) (i : Fin 4) : 0 < rowsOfEdges m p i := edgeCoordinate_pos_of_ball hball _
  have hv (p : ColourPair) (i : Fin 4) :
      rowsOfEdges m p i / n p = (5 / 4 : ℝ) + edgeMeanDeviation n m p i := by
    unfold edgeMeanDeviation
    ring
  unfold localUpperWeights
  rw [regularizedRowsEnvelope_zero_at_reference hn (fun p i => localReference_pos (edgeMeanDeviation n m p) i) hm]
  simp_rw [hv]
  change (∑ p, (n p * localGibbsRow (edgeMeanDeviation n m p) + (3 / 2 : ℝ) * (n p * Real.log (n p)))) ≤ _
  rw [sum_local_rows_decomposition ho]
  let u := m - uniformEdges
  let N (v : Fin 9) := n (decodeColourPair v)
  let A (v : Fin 9) := (-(99 / 199 : ℝ) * inverseQuadratic (rowDeviation u v) +
    rowNormSq (rowDeviation u v) / (4 * (5 / 4 - 1 / 2500))) * (N v)⁻¹
  have hA (v : Fin 9) : N v *
      (localGibbsRow (edgeMeanDeviation n m (decodeColourPair v)) - logFactor uniformSpectrumProbability) ≤ A v := by
    let p := decodeColourPair v
    have hδ (i : Fin 4) : |edgeMeanDeviation n m p i| ≤ (1 / 2500 : ℝ) :=
      normalizedEdgeDeviation_abs_of_ball hclose hball p _
    calc
      _ ≤ n p * (-(99 / 199 : ℝ) * inverseQuadratic (edgeMeanDeviation n m p) +
          rowNormSq (edgeMeanDeviation n m p) / (4 * (5 / 4 - 1 / 2500))) :=
        mul_le_mul_of_nonneg_left (localGibbsRow_sub_uniform_le _ (edgeMeanDeviation_sum hn hdegree p) hδ) (hn p).le
      _ = _ := by
        simpa only [A, p, N, u, encode_decode_colourPair] using
          row_correction_normalize hn hdegree p (-(99 / 199 : ℝ)) (4 * (5 / 4 - 1 / 2500))
  have hE : (3 / 2 : ℝ) * (∑ v, N v * Real.log (N v)) + (3 / 2 : ℝ) * Real.log 9 ≤
      (3 / 4 : ℝ) * (9001 / 1000) * ∑ v, degreeChange u v ^ 2 := by
    have h := (overlapEntropy_bounds N (overlapPerturbation_sum ho) (fun v => hclose (decodeColourPair v))).2
    simp_rw [show ∀ v, degreeChange u v = N v - 1 / 9 from degreeChange_sub_uniform hdegree]
    linarith only [h]
  exact (add_le_add (add_le_add le_rfl (sum_le_sum (fun v _ => hA v))) hE).trans_eq (by
    change uniformLogValue + (∑ v, A v) + _ = uniformLogValue + ((∑ v, A v) + _)
    ring)

end QEDE060
