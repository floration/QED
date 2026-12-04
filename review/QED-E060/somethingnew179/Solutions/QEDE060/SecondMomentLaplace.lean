import Solutions.QEDE060.ActualSpectralHessian
import Solutions.QEDE060.HistogramAmplitude
import Solutions.QEDE060.HistogramTail
import Solutions.QEDE060.SecondMomentConstants
import Solutions.QEDE060.SecondMomentGrid

/-!
# Applying discrete Laplace's method to the second moment
-/

open Filter Finset
open scoped Topology
open QEDE060.DiscreteLaplace QEDE060.SpectralLattice

namespace QEDE060.DoubleRainbow

noncomputable def allScaledHistogramWeights (m : ℕ) : ℝ :=
  ∑ h : JointHistogram m, scaledHistogramWeight h

private noncomputable def localScaledHistogramWeights (m : ℕ) (r : ℝ) : ℝ :=
  open Classical in
  ∑ h : AdmissibleHistogram m, if HistogramInWindow r h then scaledHistogramWeight h.val else 0

private theorem scaledHistogramWeight_nonneg {m : ℕ} (h : JointHistogram m) : 0 ≤ scaledHistogramWeight h :=
  div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

open Classical in
private theorem allScaledHistogramWeights_eq (m : ℕ) :
    allScaledHistogramWeights m = ∑ h : AdmissibleHistogram m, scaledHistogramWeight h.val := by
  classical
  rw [allScaledHistogramWeights, ← sum_subtype (p := fun h : JointHistogram m =>
    histogramHasBalancedMargins h ∧ histogramReciprocal h)
    (univ.filter fun h => histogramHasBalancedMargins h ∧ histogramReciprocal h) (by simp)
    scaledHistogramWeight]
  symm
  apply sum_subset (filter_subset _ _)
  intro h _ hnot
  have hcontra : ¬ (histogramHasBalancedMargins h ∧ histogramReciprocal h) :=
    fun ha => hnot (mem_filter.mpr ⟨mem_univ _, ha⟩)
  by_cases hb : histogramHasBalancedMargins h
  · have hr : ¬ histogramReciprocal h := fun hi => hcontra ⟨hb, hi⟩
    simp [scaledHistogramWeight, histogramSecondMomentTerm, hb, hr]
  · simp [scaledHistogramWeight, histogramSecondMomentTerm, hb]

private theorem localScaledHistogramWeights_eq {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r) :
    localScaledHistogramWeights m r =
      ∑ k : (momentLatticeBox m r : Type), scaledHistogramWeight (histogramOfWindow hm hpos k.property).val := by
  classical
  unfold localScaledHistogramWeights
  rw [← sum_filter, sum_subtype (p := HistogramInWindow r) _ (by simp) (fun h => scaledHistogramWeight h.val)]
  exact ((histogramWindowEquiv hm hpos).sum_comp
    (fun h : {h : AdmissibleHistogram m // HistogramInWindow r h} => scaledHistogramWeight h.val.val)).symm

private theorem difference_bounds (m : ℕ) (r : ℝ) :
    0 ≤ allScaledHistogramWeights m - localScaledHistogramWeights m r ∧
      allScaledHistogramWeights m - localScaledHistogramWeights m r ≤ scaledHistogramTail r m := by
  classical
  rw [allScaledHistogramWeights_eq, localScaledHistogramWeights, ← sum_sub_distrib]
  have h (a : AdmissibleHistogram m) : scaledHistogramWeight a.val -
      (if HistogramInWindow r a then scaledHistogramWeight a.val else 0) =
      if HistogramInWindow r a then 0 else scaledHistogramWeight a.val := by split_ifs <;> simp
  simp_rw [h]
  constructor
  · exact sum_nonneg fun a _ => by split_ifs; exacts [le_rfl, scaledHistogramWeight_nonneg a.val]
  · let f (a : JointHistogram m) : ℝ := if ∃ p s, r ≤ |normalizedSpectralHistogram a p s - uniformSpectralArray p s|
        then scaledHistogramWeight a else 0
    calc
      _ ≤ ∑ a : AdmissibleHistogram m, f a.val := by
        apply sum_le_sum
        intro a _
        by_cases ha : HistogramInWindow r a
        · rw [if_pos ha]
          unfold f
          split_ifs
          · exact scaledHistogramWeight_nonneg a.val
          · exact le_rfl
        · rw [if_neg ha]
          unfold f
          rw [if_pos (not_histogramInWindow_far ha)]
      _ ≤ ∑ a : JointHistogram m, f a := by
        rw [← sum_subtype (p := fun h : JointHistogram m => histogramHasBalancedMargins h ∧ histogramReciprocal h)
          (univ.filter fun h => histogramHasBalancedMargins h ∧ histogramReciprocal h) (by simp) f]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => by
          unfold f
          split_ifs
          · exact scaledHistogramWeight_nonneg a
          · exact le_rfl)
      _ = _ := by simp only [scaledHistogramTail, sum_filter, f]

private noncomputable def windowHistogram {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    (k : Fin 301 → ℤ) : JointHistogram m :=
  open Classical in
  if hk : k ∈ momentLatticeBox m r then (histogramOfWindow hm hpos hk).val else
    LabelledHistograms.histogramOf (fun (_ : Fin (6 * m)) =>
      ((((0 : Fin 3), (0 : Fin 3)), Classical.choice (inferInstance : Nonempty FactorSpectrum)) : JointLabel))

private theorem windowHistogram_eq {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) :
    windowHistogram hm hpos k = (histogramOfWindow hm hpos hk).val := by
  classical
  exact dif_pos hk

private theorem normalized_windowHistogram {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) :
    normalizedSpectralHistogram (windowHistogram hm hpos k) =
      uniformSpectralArray + spectralDirection (displacement (momentScale m) (momentShift m) k) := by
  rw [windowHistogram_eq hm hpos hk, histogramOfWindow_normalized hm hpos hk, displacement_eq_centeredFreePoint hm]

private theorem window_label_lower {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) (l : JointLabel) :
    (1 / 16200 : ℝ) ≤ histogramLabelRatio (windowHistogram hm hpos k) l := by
  rw [histogramLabelRatio_eq, normalized_windowHistogram hm hpos hk, displacement_eq_centeredFreePoint hm]
  exact hpos _ ((mem_momentLatticeBox hm r k).mp hk) l.1 l.2

private theorem window_scaled_sum_identity {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r) :
    momentOrder m ^ 2 * localScaledHistogramWeights m r =
      (1 / momentScale m) ^ 301 * ∑ k ∈ momentLatticeBox m r, histogramAmplitude (windowHistogram hm hpos k) *
        Real.exp (momentScale m ^ 2 * (spectralChartObjective (displacement (momentScale m) (momentShift m) k) -
          spectralChartObjective 0)) := by
  rw [localScaledHistogramWeights_eq hm hpos]
  let w (k : Fin 301 → ℤ) := histogramAmplitude (windowHistogram hm hpos k) *
    Real.exp (momentScale m ^ 2 * (spectralChartObjective (displacement (momentScale m) (momentShift m) k) -
      spectralChartObjective 0))
  change _ = (1 / momentScale m) ^ 301 * ∑ k ∈ momentLatticeBox m r, w k
  rw [← sum_coe_sort (momentLatticeBox m r) w, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  let h := histogramOfWindow hm hpos k.property
  have heq : windowHistogram hm hpos k.val = h.val := windowHistogram_eq hm hpos k.property
  have hd (l : JointLabel) : 0 < histogramCount h.val l := by
    have hlo := window_label_lower hm hpos k.property l
    rw [heq] at hlo
    by_contra! hz
    rw [histogramLabelRatio, Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at hlo
    norm_num at hlo
  have hquad : momentOrder m ^ 2 / momentScale m ^ 305 = (1 / momentScale m) ^ 301 := by
    rw [← momentScale_sq m, ← pow_mul, div_pow, one_pow]
    norm_num only
    rw [show (305 : ℕ) = 4 + 301 by decide, pow_add]
    field_simp [(momentScale_pos hm).ne']
  have hA := histogram_weight_eq_main_amplitude hm h.property.1 h.property.2 hd
  have hMain := histogramLogMain_eq_objective hm h.property.1 h.property.2
  have hnorm := normalized_windowHistogram hm hpos k.property
  rw [heq] at hnorm
  change momentOrder m ^ 2 * scaledHistogramWeight h.val = (1 / momentScale m) ^ 301 * w k.val
  unfold scaledHistogramWeight secondMomentExponentialScale w
  rw [hA, hMain, hnorm, heq, momentScale_sq, spectralChartObjective_zero]
  change momentOrder m ^ 2 *
    (Real.exp (momentOrder m * spectralChartObjective (displacement (momentScale m) (momentShift m) k.val) +
        (5 / 2 : ℝ) * momentOrder m * (Real.log (momentOrder m) - 1)) * histogramAmplitude h.val /
        momentScale m ^ 305 /
      Real.exp (momentOrder m * uniformLogValue + (5 / 2 : ℝ) * momentOrder m * (Real.log (momentOrder m) - 1))) = _
  rw [← hquad, mul_sub (momentOrder m)
    (spectralChartObjective (displacement (momentScale m) (momentShift m) k.val)) uniformLogValue, Real.exp_sub]
  have hcommon : (Real.exp (momentOrder m * spectralChartObjective (displacement (momentScale m) (momentShift m) k.val) +
      (5 / 2 : ℝ) * momentOrder m * (Real.log (momentOrder m) - 1))) /
      Real.exp (momentOrder m * uniformLogValue + (5 / 2 : ℝ) * momentOrder m * (Real.log (momentOrder m) - 1)) =
    Real.exp (momentOrder m * spectralChartObjective (displacement (momentScale m) (momentShift m) k.val)) /
      Real.exp (momentOrder m * uniformLogValue) := by
    rw [Real.exp_add, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  linear_combination momentOrder m ^ 2 * histogramAmplitude h.val / (momentScale m) ^ 305 * hcommon

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem limit_window_sum {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hpos : SpectralBoxPositive r)
    (hLocal : ∀ y : Fin 301 → ℝ, (∀ i, |y i| ≤ r) →
      spectralChartObjective y - spectralChartObjective 0 ≤ -c * sumSquares y) :
    Tendsto (fun m => momentOrder (m + 1) ^ 2 * localScaledHistogramWeights (m + 1) r) atTop
      (𝓝 SecondMomentConstants.laplaceConstant) := by
  let t (m : ℕ) := momentScale (m + 1)
  let a (m : ℕ) := momentShift (m + 1)
  let S (m : ℕ) := momentLatticeBox (m + 1) r
  let A (m : ℕ) (k : Fin 301 → ℤ) := histogramAmplitude (windowHistogram (Nat.succ_pos m) hpos k)
  let C := histogramAmplitudeBound (1 / 16200)
  have ht₀ (m : ℕ) : 0 < t m := momentScale_pos (Nat.succ_pos m)
  have hN : Tendsto (fun m : ℕ => 6 * (m + 1)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by decide : (0 : ℕ) < 6)).comp
      (tendsto_add_atTop_nat 1)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hBox (m) (k : Fin 301 → ℤ) : k ∈ S m ↔ ∀ i, |displacement (t m) (a m) k i| ≤ r :=
    mem_latticeBox (ht₀ m) (a m) r k
  have hAmp (m) (k : Fin 301 → ℤ) (hk : k ∈ S m) : |A m k| ≤ C := by
    let h := windowHistogram (Nat.succ_pos m) hpos k
    change |histogramAmplitude h| ≤ C
    rw [abs_of_pos (histogramAmplitude_pos h)]
    exact histogramAmplitude_le (by norm_num) (Nat.succ_pos m) (window_label_lower (Nat.succ_pos m) hpos hk)
  have hLimit (x : Fin 301 → ℝ) :
      Tendsto (fun m => A m (LatticeRiemann.floorIndex (t m) (a m) x)) atTop
        (𝓝 (((2 : ℝ) ^ 90 * 3 ^ 558 * 5 ^ 171) / (Real.sqrt (2 * Real.pi)) ^ 305)) := by
    apply tendsto_histogramAmplitude_at_uniform hN
    have hcont : Continuous (fun y : Fin 301 → ℝ => uniformSpectralArray + spectralDirection y) :=
      continuous_const.add spectralDirection_continuous
    have hh := hcont.continuousAt.tendsto.comp (tendsto_displacement_floorIndex ht a x)
    simp only [map_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_floorIndex_mem_of_box ht a S hr hBox x] with m hk
    exact (normalized_windowHistogram (Nat.succ_pos m) hpos hk).symm
  have h := tendsto_laplace_sum_of_box ActualSpectralHessian.H_posDef
    (spectralChart_quadraticExpansion ActualSpectralHessian.H_quadratic) ht₀ ht a S A hr hc
    (histogramAmplitudeBound_pos _).le hBox hLocal (Eventually.of_forall hAmp) hLimit
  rw [← integral_matrixGaussian ActualSpectralHessian.H_posDef, SecondMomentConstants.amplitude_mul_gaussian] at h
  exact h.congr' (Eventually.of_forall fun m => (window_scaled_sum_identity (Nat.succ_pos m) hpos).symm)

private theorem limit_scaled_difference {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m => momentOrder m ^ 2 * (allScaledHistogramWeights m - localScaledHistogramWeights m r))
      atTop (𝓝 0) := by
  have hLim := (tendsto_scaledHistogramTail hcover hr 2).const_mul (36 : ℝ)
  simp only [mul_zero] at hLim
  refine squeeze_zero (fun m => mul_nonneg (sq_nonneg _) (difference_bounds m r).1) ?_ hLim
  intro m
  have hN : momentOrder m ≤ 6 * ((m : ℝ) + 1) := by
    unfold momentOrder
    push_cast
    linarith
  have hN₂ : momentOrder m ^ 2 ≤ 36 * ((m : ℝ) + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (6 * m : ℕ)) hN 2
    exact h.trans_eq (by ring)
  have htail : 0 ≤ scaledHistogramTail r m := sum_nonneg fun h _ => scaledHistogramWeight_nonneg h
  calc
    _ ≤ momentOrder m ^ 2 * scaledHistogramTail r m :=
      mul_le_mul_of_nonneg_left (difference_bounds m r).2 (sq_nonneg _)
    _ ≤ (36 * ((m : ℝ) + 1) ^ 2) * scaledHistogramTail r m := mul_le_mul_of_nonneg_right hN₂ htail
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- The scaled second-moment sum converges to the exact Laplace constant when
the integer cover passes the checker. -/
theorem tendsto_scaledHistogramSum_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) :
    Tendsto (fun m => ((6 * m : ℕ) : ℝ) ^ 2 * SecondMomentConstants.scaledHistogramSum m) atTop
      (𝓝 SecondMomentConstants.laplaceConstant) := by
  obtain ⟨r₁, hr₁, hp₁⟩ := exists_spectralBoxPositive
  obtain ⟨c, hc, hcoer⟩ := quadratic_coercive ActualSpectralHessian.H_posDef
  obtain ⟨r₂, hr₂, hQuadr⟩ := exists_laplaceBox hc
    (spectralChart_quadraticExpansion ActualSpectralHessian.H_quadratic) hcoer
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hpos := spectralBoxPositive_mono hp₁ (min_le_left r₁ r₂)
  have hLocal := limit_window_sum hr (div_pos hc (by norm_num : (0 : ℝ) < 4)) hpos
    (fun y hy => hQuadr y (fun i => (hy i).trans (min_le_right r₁ r₂)))
  have hDiff := (limit_scaled_difference hcover hr).comp (tendsto_add_atTop_nat 1)
  have hSum := hLocal.add hDiff
  simp only [add_zero] at hSum
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  refine hSum.congr' (Eventually.of_forall fun m => ?_)
  change momentOrder (m + 1) ^ 2 * localScaledHistogramWeights (m + 1) r +
      momentOrder (m + 1) ^ 2 * (allScaledHistogramWeights (m + 1) - localScaledHistogramWeights (m + 1) r) =
    momentOrder (m + 1) ^ 2 * allScaledHistogramWeights (m + 1)
  ring

theorem tendsto_normalized_secondMoment_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) :
    Tendsto (fun m => SecondMomentConstants.secondMoment m / (SecondMomentConstants.firstMoment m) ^ 2)
      atTop (𝓝 (Real.exp OpenProblems.QEDE060.cycleCorrectionSum)) :=
  SecondMomentConstants.normalized_second_moment (tendsto_scaledHistogramSum_of_cover hcover)

end QEDE060.DoubleRainbow
