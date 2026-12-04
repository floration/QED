import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Solutions.QEDE060.MarkedEdgeSamplingLimit
import Solutions.QEDE060.SecondMomentLaplace

/-!
# The histogram weight of prescribed marks

The with-replacement double-colour requirement is a bounded continuous
function of the normalized spectral histogram. The unmarked Laplace
estimate and its tail bound therefore suffice for the marked estimate.
-/

open Filter Finset OpenProblems.QEDE060
open scoped Topology
open MarkedEdgeSampling

namespace QEDE060.DoubleRainbow

private noncomputable def jointTypeProduct {j : ℕ} (a b : Fin j → Fin 3)
    (d : SpectralArray) : ℝ :=
  ∏ i : Fin j, (2 / 5 : ℝ) *
    (spectralEdgeMass d (a i,a i) (b i,b i) + spectralEdgeMass d (a i,b i) (b i,a i))

/-- The probability of the mark requirements in both colourings, as a
bounded function on the ambient spectral space. -/
noncomputable def markedFactor {j : ℕ} (a b : Fin j → Fin 3) (d : SpectralArray) : ℝ :=
  min 1 (max 0 (jointTypeProduct a b d))

theorem markedFactor_bounds {j : ℕ} (a b : Fin j → Fin 3) (d : SpectralArray) :
    0 ≤ markedFactor a b d ∧ markedFactor a b d ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem markedFactor_continuous {j : ℕ} (a b : Fin j → Fin 3) :
    Continuous (markedFactor a b) := by
  apply continuous_const.min (continuous_const.max _)
  unfold jointTypeProduct
  exact continuous_finsetProd _ fun i _ =>
    ((continuous_spectralEdgeMass _ _).add (continuous_spectralEdgeMass _ _)).const_mul _

private theorem uniform_edgeMass {u v : ColourPair} (h : tangentAdjacent u v) :
    spectralEdgeMass uniformSpectralArray u v = 5 / 36 := by
  rw [spectralEdgeMass, if_pos h]
  change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) (tangentSlot u v) = _
  rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
  norm_num

theorem markedFactor_uniform {j : ℕ} (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    markedFactor a b uniformSpectralArray = (1 / 9 : ℝ)^j := by
  have h (i : Fin j) :
      spectralEdgeMass uniformSpectralArray (a i,a i) (b i,b i) = 5 / 36 ∧
      spectralEdgeMass uniformSpectralArray (a i,b i) (b i,a i) = 5 / 36 :=
    ⟨uniform_edgeMass ⟨hab i,hab i⟩, uniform_edgeMass ⟨hab i,(hab i).symm⟩⟩
  have hp : jointTypeProduct a b uniformSpectralArray = (1 / 9 : ℝ)^j := by
    unfold jointTypeProduct
    simp only [fun i => (h i).1, fun i => (h i).2]
    norm_num [div_pow]
  have hb : (1 / 9 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [markedFactor, hp, max_eq_right (by positivity), min_eq_right hb]

private theorem probability_mem_unit {α : Type*} [Fintype α] {j : ℕ}
    (hα : 0 < Fintype.card α) (P : Sample j α → Prop) :
    0 ≤ probability P ∧ probability P ≤ 1 := by
  classical
  have hc : sampleCount P ≤ (Fintype.card α)^j := by
    unfold sampleCount
    rw [Nat.card_eq_fintype_card, ← Fintype.card_pi_const]
    exact Fintype.card_subtype_le P
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  exact ⟨div_nonneg (by positivity) (pow_nonneg hn.le _),
    (div_le_one (pow_pos hn _)).mpr (by exact_mod_cast hc)⟩

/-- On the histogram of two actual colourings, the bounded factor equals
the with-replacement sampling probability exactly. -/
theorem probability_double_eq_markedFactor {m j : ℕ} (hm : 0 < m)
    {p : Pairing (6*m)} {c : Fin (6*m) → ColourPair} {t : Fin (6*m) → FactorSpectrum}
    (ht : hasAssignedSpectra c t p) (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    probability (fun f : Sample j (Edge p) => ∀ i, DoubleType c (a i) (b i) (a i) (b i) (f i)) =
      markedFactor a b (normalizedSpectralHistogram (LabelledHistograms.histogramOf (fun i => (c i,t i)))) := by
  let P (f : Sample j (Edge p)) := ∀ i, DoubleType c (a i) (b i) (a i) (b i) (f i)
  have he : probability P =
      jointTypeProduct a b (normalizedSpectralHistogram (LabelledHistograms.histogramOf (fun i => (c i,t i)))) := by
    unfold P jointTypeProduct
    rw [probability_coordinates]
    apply Finset.prod_congr rfl
    intro i _
    rw [doubleType_count ht (hab i) (hab i), card_edge_mulSix]
    simp only [normalizedSpectralHistogram_edgeMass, histogram_observed_edgeMass]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast
    field_simp [hm'.ne']
    ring
  have hunit := probability_mem_unit (show 0 < Fintype.card (Edge p) by rw [card_edge_mulSix]; omega) P
  change probability P = _
  rw [markedFactor, ← he, max_eq_right hunit.1, min_eq_right hunit.2]

private theorem scaledHistogramWeight_nonneg {m : ℕ} (h : JointHistogram m) :
    0 ≤ scaledHistogramWeight h := by unfold scaledHistogramWeight secondMomentExponentialScale; positivity

private theorem moment_order_sq_tail {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m => ((6*m : ℕ) : ℝ)^2 * scaledHistogramTail r m) atTop (𝓝 0) := by
  have h := (tendsto_scaledHistogramTail hcover hr 2).const_mul (36 : ℝ)
  simp only [mul_zero] at h
  refine squeeze_zero (fun m => mul_nonneg (sq_nonneg _) (sum_nonneg fun h _ => scaledHistogramWeight_nonneg h))
    (fun m => ?_) h
  have hm0 : ((6*m : ℕ) : ℝ) ≤ 6 * ((m : ℝ)+1) := by
    push_cast
    linarith
  have hm : ((6*m : ℕ) : ℝ)^2 ≤ 36 * ((m : ℝ)+1)^2 :=
    (pow_le_pow_left₀ (by positivity) hm0 2).trans_eq (by ring)
  calc
    _ ≤ (36 * ((m : ℝ)+1)^2) * scaledHistogramTail r m :=
      mul_le_mul_of_nonneg_right hm (sum_nonneg fun h _ => scaledHistogramWeight_nonneg h)
    _ = _ := by ring

/-- A bounded continuous observable of the spectrum contributes its value
at the uniform density to the leading Laplace constant. -/
theorem tendsto_weightedHistogram_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true)
    (W : SpectralArray → ℝ) (hW : Continuous W) (hunit : ∀ d, 0 ≤ W d ∧ W d ≤ 1) :
    Tendsto (fun m => ((6*m : ℕ) : ℝ)^2 *
      ∑ h : JointHistogram m, scaledHistogramWeight h * W (normalizedSpectralHistogram h))
      atTop (𝓝 (W uniformSpectralArray * SecondMomentConstants.laplaceConstant)) := by
  classical
  let N (m : ℕ) : ℝ := ((6*m : ℕ) : ℝ)
  let q := W uniformSpectralArray
  let L := SecondMomentConstants.laplaceConstant
  let U m := N m ^ 2 * SecondMomentConstants.scaledHistogramSum m
  let E m := N m ^ 2 *
    ∑ h : JointHistogram m, scaledHistogramWeight h * (W (normalizedSpectralHistogram h) - q)
  have hu : Tendsto U atTop (𝓝 L) := tendsto_scaledHistogramSum_of_cover hcover
  have hL : 0 < L := by
    have hd : 0 < ActualSpectralHessian.H.det := by rw [ActualSpectralHessian.H_det]; positivity
    unfold L SecondMomentConstants.laplaceConstant SecondMomentConstants.uniformAmplitude
    positivity
  have hE : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let η := δ / (2 * (L+1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨r, hr, hR⟩ := Metric.continuousAt_iff.mp
      (hW.continuousAt (x := uniformSpectralArray)) η hη
    have hnear (d : SpectralArray) (hd : ∀ p s, |d p s - uniformSpectralArray p s| < r) :
        |W d - q| ≤ η := by
      have hh : dist d uniformSpectralArray < r := by
        rw [dist_pi_lt_iff hr]
        intro p
        rw [dist_pi_lt_iff hr]
        intro s
        simpa [Real.dist_eq] using hd p s
      exact (by simpa only [Real.dist_eq] using hR hh : |W d - q| < η).le
    have hj (d : SpectralArray) : |W d - q| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hunit d).1,(hunit uniformSpectralArray).2],
        by linarith [(hunit d).2,(hunit uniformSpectralArray).1]⟩
    have hsum (m : ℕ) : |E m| ≤ η * U m + N m ^ 2 * scaledHistogramTail r m := by
      have hp (h : JointHistogram m) :
          |scaledHistogramWeight h * (W (normalizedSpectralHistogram h) - q)| ≤
            η * scaledHistogramWeight h +
              if ∃ p s, r ≤ |normalizedSpectralHistogram h p s - uniformSpectralArray p s|
              then scaledHistogramWeight h else 0 := by
        rw [abs_mul, abs_of_nonneg (scaledHistogramWeight_nonneg h)]
        split_ifs with hbad
        · exact (mul_le_mul_of_nonneg_left (hj _) (scaledHistogramWeight_nonneg h)).trans
            (by rw [mul_one]; exact le_add_of_nonneg_left (mul_nonneg hη.le (scaledHistogramWeight_nonneg h)))
        · push Not at hbad
          rw [add_zero, mul_comm η]
          exact mul_le_mul_of_nonneg_left (hnear _ hbad) (scaledHistogramWeight_nonneg h)
      have hh := (abs_sum_le_sum_abs _ (univ : Finset (JointHistogram m))).trans
        (Finset.sum_le_sum (fun h _ => hp h))
      simp only [sum_add_distrib, ← mul_sum, ← sum_filter] at hh
      unfold E U SecondMomentConstants.scaledHistogramSum scaledHistogramTail
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
      ring
    have hUt := (tendsto_order.1 hu).2 (L+1) (lt_add_one L)
    have htail := (tendsto_order.1 (moment_order_sq_tail hcover hr)).2 (δ/2) (by linarith)
    filter_upwards [hUt,htail] with m hUm htm
    rw [Real.dist_eq, sub_zero]
    have hηU : η * U m < δ/2 := by
      have hh := mul_lt_mul_of_pos_left hUm hη
      have heq : η * (L+1) = δ/2 := by
        dsimp [η]
        field_simp [(show L+1 ≠ 0 by positivity)]
      rwa [heq] at hh
    exact (hsum m).trans_lt (by linarith)
  have hq := (hu.const_mul q).add hE
  simp only [add_zero] at hq
  apply hq.congr'
  exact Eventually.of_forall fun m => by
    unfold U E SecondMomentConstants.scaledHistogramSum
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, N]
    ring

noncomputable def markedScaledHistogramSum {j : ℕ} (a b : Fin j → Fin 3) (m : ℕ) : ℝ :=
  ∑ h : JointHistogram m, scaledHistogramWeight h * markedFactor a b (normalizedSpectralHistogram h)

theorem tendsto_markedScaledHistogramSum_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {j : ℕ} (a b : Fin j → Fin 3)
    (hab : ∀ i, a i ≠ b i) :
    Tendsto (fun m => ((6*m : ℕ) : ℝ)^2 * markedScaledHistogramSum a b m)
      atTop (𝓝 ((1 / 9 : ℝ)^j * SecondMomentConstants.laplaceConstant)) := by
  simpa only [markedScaledHistogramSum, markedFactor_uniform a b hab] using
    tendsto_weightedHistogram_of_cover hcover (markedFactor a b) (markedFactor_continuous a b)
      (markedFactor_bounds a b)

end QEDE060.DoubleRainbow
