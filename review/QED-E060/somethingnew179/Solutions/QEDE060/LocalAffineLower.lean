import Solutions.QEDE060.LocalEntropyAssembly

/-! Lower bound for the affine spectral array near the uniform point. -/

open Finset

namespace QEDE060

open LocalPeakGeometry LocalPeakQuantitative LocalSpectrumLaw UniformHessian

private noncomputable def normalizedAffineRow (δ : RowVector) (s : FactorSpectrum) : ℝ :=
  affineLaw δ (spectrumIndexEquiv.symm s)

private theorem normalizedAffineRow_sum (δ : RowVector) : ∑ s, normalizedAffineRow δ s = 1 := by
  rw [← spectrumIndexEquiv.sum_comp]
  simp only [normalizedAffineRow, Equiv.symm_apply_apply, affineLaw_sum]

private theorem normalizedAffineRow_mean (δ : RowVector) (hδ : ∑ i, δ i = 0) (i : Fin 4) :
    factorEdgeMass (normalizedAffineRow δ) i = 5 / 4 + δ i := by
  have hc (s : SpectrumIndex) :
      (spectrumCount (spectrumIndexEquiv s) i : ℝ) = centeredSpectrum s i + 5 / 4 := by
    rw [centeredSpectrum_eq_count, sub_add_cancel]
  rw [factorEdgeMass, ← spectrumIndexEquiv.sum_comp]
  simp only [normalizedAffineRow, Equiv.symm_apply_apply, hc, mul_add, sum_add_distrib, ← sum_mul,
    affineLaw_sum, affineLaw_mean δ hδ, one_mul, add_comm]

private theorem normalizedAffineRow_logFactor_lower (δ : RowVector) (hzero : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    Real.log 900 + (5 / 2 : ℝ) * Real.log (5 / 4) +
      (-(100 / 199 : ℝ) * inverseQuadratic δ + rowNormSq δ / (4 * (5 / 4 + 1 / 2500))) ≤
      logFactor (normalizedAffineRow δ) := by
  have he := affineLaw_weightedEntropy_lower δ hzero hδ
  change Real.log 900 - (100 / 199 : ℝ) * inverseQuadratic δ ≤
    weightedEntropy (normalizedAffineRow δ) factorSpectrumWeight at he
  have hr := (rowEntropy_bounds δ hzero hδ).1
  simp only [logFactor, normalizedAffineRow_mean δ hzero]
  linarith only [he, hr]

private theorem affineSpectralArray_logFactor_lower {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hδ : ∀ p i, |edgeMeanDeviation n m p i| ≤ (1 / 2500 : ℝ)) (p : ColourPair) :
    let δ := edgeMeanDeviation n m p
    n p * (Real.log 900 + (5 / 2 : ℝ) * Real.log (5 / 4) +
      (-(100 / 199 : ℝ) * inverseQuadratic δ + rowNormSq δ / (4 * (5 / 4 + 1 / 2500)))) +
      (3 / 2 : ℝ) * (n p * Real.log (n p)) ≤ logFactor (affineSpectralArray n m p) := by
  let δ := edgeMeanDeviation n m p
  change _ ≤ logFactor (fun s => n p * normalizedAffineRow δ s)
  rw [logFactor_scale _ (hn p).ne' _ (normalizedAffineRow_sum δ), mul_comm (logFactor _)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (normalizedAffineRow_logFactor_lower δ (edgeMeanDeviation_sum hn hdegree p) (hδ p)) (hn p).le) le_rfl

/-- The feasible affine array attains the lower correction in the edge ball. -/
theorem affineSpectralArray_objective_lower {n : Overlap} {m : EdgeVector} (hn : IsOverlap n)
    (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hball : distanceSq m uniformEdges ≤ 1 / 10000000000) :
    uniformLogValue + lowerCorrection (m - uniformEdges) (fun v => n (decodeColourPair v)) ≤
      logSpectralObjective (affineSpectralArray n m) := by
  have hpos := overlap_pos_of_close hclose
  have hδ (p : ColourPair) (i : Fin 4) : |edgeMeanDeviation n m p i| ≤ (1 / 2500 : ℝ) :=
    normalizedEdgeDeviation_abs_of_ball hclose hball p (incident (encodeColourPair p) i)
  let r (p : ColourPair) := Real.log 900 + (5 / 2 : ℝ) * Real.log (5 / 4) +
    (-(100 / 199 : ℝ) * inverseQuadratic (edgeMeanDeviation n m p) +
      rowNormSq (edgeMeanDeviation n m p) / (4 * (5 / 4 + 1 / 2500)))
  have hrows : (∑ p, (n p * r p + (3 / 2 : ℝ) * (n p * Real.log (n p)))) ≤
      logSpectralObjective (affineSpectralArray n m) :=
    sum_le_sum fun p _ => affineSpectralArray_logFactor_lower hpos hdegree hδ p
  refine le_trans ?_ hrows
  rw [sum_local_rows_decomposition hn r]
  let u := m - uniformEdges
  let N (v : Fin 9) := n (decodeColourPair v)
  have hnormalize (v : Fin 9) : N v * (r (decodeColourPair v) - logFactor uniformSpectrumProbability) =
      (-(100 / 199 : ℝ) * inverseQuadratic (rowDeviation u v) +
        rowNormSq (rowDeviation u v) / (4 * (5 / 4 + 1 / 2500))) * (N v)⁻¹ := by
    have hbase (p : ColourPair) : r p - logFactor uniformSpectrumProbability =
        -(100 / 199 : ℝ) * inverseQuadratic (edgeMeanDeviation n m p) +
          rowNormSq (edgeMeanDeviation n m p) / (4 * (5 / 4 + 1 / 2500)) := by
      rw [logFactor_uniform_eq]
      simp only [r, add_sub_cancel_left]
    rw [hbase]
    simpa only [N, u, encode_decode_colourPair] using
      row_correction_normalize hpos hdegree (decodeColourPair v) (-(100 / 199 : ℝ))
        (4 * (5 / 4 + 1 / 2500))
  have hdeg (v : Fin 9) : N v - 1 / 9 = degreeChange u v :=
    (degreeChange_sub_uniform hdegree v).symm
  have hentropy := (overlapEntropy_bounds N (overlapPerturbation_sum hn)
    (fun v => hclose (decodeColourPair v))).1
  simp only [hdeg] at hentropy
  change uniformLogValue + lowerCorrection u N ≤
    uniformLogValue + (∑ v, N v * (r (decodeColourPair v) - logFactor uniformSpectrumProbability)) +
      ((3 / 2 : ℝ) * (∑ v, N v * Real.log (N v)) + (3 / 2 : ℝ) * Real.log 9)
  simp only [hnormalize, lowerCorrection]
  linarith only [hentropy]

/-- The affine spectral array loses at most seven times its squared edge distance. -/
theorem affineSpectralArray_objective_ge_uniform_sub_loss {n : Overlap} {m : EdgeVector}
    (hn : IsOverlap n) (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hball : distanceSq m uniformEdges ≤ 1 / 10000000000) :
    uniformLogValue - 7 * distanceSq m uniformEdges ≤
      logSpectralObjective (affineSpectralArray n m) := by
  have hl := lower_bound (m - uniformEdges) (fun v => n (decodeColourPair v))
    (fun v => overlap_inv_of_close hclose (decodeColourPair v))
  change -(7 : ℝ) * distanceSq m uniformEdges ≤
    lowerCorrection (m - uniformEdges) (fun v => n (decodeColourPair v)) at hl
  linarith only [hl, affineSpectralArray_objective_lower hn hclose hdegree hball]

/-- The lifted affine array is a feasible witness with the loss used in the sphere comparison. -/
theorem affineLiftedSpectralArray_local_witness {n : Overlap} (hn : IsOverlap n)
    (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) :
    let m := liftedEdges (overlapPerturbation n)
    let d := affineSpectralArray n m
    IsSpectralArray d n ∧ edgeVector d = m ∧ distanceSq m uniformEdges ≤ 45 / 100000000000000 ∧
      uniformLogValue - 7 * (45 / 100000000000000) ≤ logSpectralObjective d := by
  let m := liftedEdges (overlapPerturbation n)
  have hm := overlapPerturbation_zeroMargins hn
  have hnclose := overlapPerturbation_close hclose
  have hd : distanceSq m uniformEdges ≤ 45 / 100000000000000 := liftedEdges_distance _ hm hnclose
  have hball : distanceSq m uniformEdges ≤ 1 / 10000000000 := hd.trans (by norm_num)
  have hdegree (v : Fin 9) : degreeChange m v = n (decodeColourPair v) := by
    change degreeChange (liftedEdges (overlapPerturbation n)) v = _
    rw [liftedEdges_degree _ hm]
    unfold overlapPerturbation
    ring
  have hpos := overlap_pos_of_close hclose
  refine ⟨affineSpectralArray_feasible hpos hdegree (fun p i =>
    normalizedEdgeDeviation_abs_of_ball hclose hball p (incident (encodeColourPair p) i)),
    edgeVector_affineSpectralArray hpos hdegree, hd, ?_⟩
  exact (by linarith only [hd] : uniformLogValue - 7 * (45 / 100000000000000) ≤
    uniformLogValue - 7 * distanceSq m uniformEdges).trans
      (affineSpectralArray_objective_ge_uniform_sub_loss hn hclose hdegree hball)

end QEDE060
