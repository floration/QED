import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Solutions.QEDE060.HistogramObjective
import Solutions.QEDE060.HistogramWeight
import Solutions.QEDE060.SpectralTailGap

/-!
# Exponentially small second-moment tails

The logarithmic Stirling bound and the uniform spectral gap dominate every
fixed polynomial factor in the number of histograms.
-/

open Filter Finset
open scoped Topology

namespace QEDE060.DoubleRainbow

variable {m : ℕ}

theorem histogramLogMain_eq_objective (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    let N := (↑(6 * m : ℕ) : ℝ)
    histogramLogMain h = N * logSpectralObjective (normalizedSpectralHistogram h) +
      (5 / 2 : ℝ) * N * (Real.log N - 1) := by
  have hcount : (∑ l : JointLabel, (histogramCount h l : ℝ)) = (6 * m : ℕ) := by
    rw [← Nat.cast_sum, histogramCount_sum]
  have hedge : (∑ k : EdgeColours, (histogramMatchingMass h k : ℝ)) = (5 / 2 : ℝ) * (6 * m : ℕ) := by
    have h := (sum_matchingMass_eq_half_directed hr (f := fun z => (z : ℝ)) (by norm_num)).trans
      (histogramDirectedMass_sum hm hb hr)
    linarith only [h]
  have hobj := logSpectralObjective_scaled_eq hm hb hr
  dsimp only at hobj ⊢
  simp only [histogramLogMain, logFactorialMain, sum_sub_distrib, hcount, hedge] at hobj ⊢
  linear_combination -hobj

noncomputable def secondMomentExponentialScale (m : ℕ) : ℝ :=
  let N := (↑(6 * m : ℕ) : ℝ)
  Real.exp (N * uniformLogValue + (5 / 2 : ℝ) * N * (Real.log N - 1))

noncomputable def scaledHistogramWeight {m : ℕ} (h : JointHistogram m) : ℝ :=
  (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) /
    secondMomentExponentialScale m

private theorem scaledHistogramWeight_le (hm : 0 < m) {h : JointHistogram m} {η : ℝ}
    (hgap : histogramHasBalancedMargins h → histogramReciprocal h →
      logSpectralObjective (normalizedSpectralHistogram h) ≤ uniformLogValue - η) :
    scaledHistogramWeight h ≤ Real.exp (82 * (1 + (1 / 2 : ℝ) * Real.log ((5 * (6 * m) : ℕ) + 1)) -
      η * (6 * m : ℕ)) := by
  by_cases hb : histogramHasBalancedMargins h
  · by_cases hr : histogramReciprocal h
    · have hpos : (0 : ℝ) < ↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) := by
        exact_mod_cast histogramWeight_pos hb hr
      have h := log_histogram_weight_le_stirling hb hr
      rw [histogramLogMain_eq_objective hm hb hr] at h
      have hdiff := mul_le_mul_of_nonneg_left (hgap hb hr) (Nat.cast_nonneg (6 * m : ℕ) : (0 : ℝ) ≤ _)
      unfold scaledHistogramWeight secondMomentExponentialScale
      apply (div_le_iff₀ (Real.exp_pos _)).2
      rw [← Real.exp_add, ← Real.exp_log hpos, Real.exp_le_exp]
      linarith only [h, hdiff]
    · simp [scaledHistogramWeight, histogramSecondMomentTerm, hb, hr, (Real.exp_pos _).le]
  · simp [scaledHistogramWeight, histogramSecondMomentTerm, hb, (Real.exp_pos _).le]

noncomputable def scaledHistogramTail (ε : ℝ) (m : ℕ) : ℝ :=
  open Classical in
  ∑ h ∈ (univ : Finset (JointHistogram m)).filter (fun h =>
    ∃ p s, ε ≤ |normalizedSpectralHistogram h p s - uniformSpectralArray p s|), scaledHistogramWeight h

set_option maxRecDepth 10000 in
private theorem histogram_card_le (m : ℕ) : Fintype.card (JointHistogram m) ≤ (6 * m + 1) ^ 324 := by
  have hs : Fintype.card FactorSpectrum = 36 := by decide +kernel
  have hlabel : Fintype.card JointLabel = 324 := by norm_num [JointLabel, ColourPair, Fintype.card_prod, hs]
  calc
    _ ≤ Fintype.card (JointLabel → Fin (Fintype.card (Fin (6 * m)) + 1)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [hlabel]

private theorem shifted_power_exp_tendsto_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ k * Real.exp (-c * m)) atTop (𝓝 0) := by
  have hl : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc).comp hl).const_mul (Real.exp c)
  simp only [mul_zero] at h
  convert h using 1
  funext m
  change ((m : ℝ) + 1) ^ k * Real.exp (-c * m) =
    Real.exp c * (((m : ℝ) + 1) ^ (k : ℝ) * Real.exp (-c * ((m : ℝ) + 1)))
  rw [Real.rpow_natCast, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- After dividing by its common exponential factor, the tail tends to zero
even after multiplying by any fixed power of the order. -/
theorem tendsto_scaledHistogramTail {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ k * scaledHistogramTail ε m) atTop (𝓝 0) := by
  classical
  obtain ⟨η, hη, hgap⟩ := uniform_spectral_tail_gap hcover hε
  let C := (Real.exp 82 * (7 : ℝ) ^ 324 * (31 : ℝ) ^ 41)
  have hlim := (shifted_power_exp_tendsto_zero (k + 365) (show 0 < η * 6 by positivity)).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun m => mul_nonneg (by positivity)
      (sum_nonneg fun h _ => div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    let N := (↑(6 * m : ℕ) : ℝ)
    let B := Real.exp (82 * (1 + (1 / 2 : ℝ) * Real.log ((5 * (6 * m) : ℕ) + 1)) - η * N)
    have hb : 0 ≤ B := (Real.exp_pos _).le
    have hsum : scaledHistogramTail ε m ≤ ((6 * (m : ℝ) + 1) ^ 324) * B := by
      let S : Finset (JointHistogram m) := (univ : Finset (JointHistogram m)).filter (fun h =>
        ∃ p s, ε ≤ |normalizedSpectralHistogram h p s - uniformSpectralArray p s|)
      change (∑ h ∈ S, scaledHistogramWeight h) ≤ _
      have hcard : (#S : ℝ) ≤ (6 * (m : ℝ) + 1) ^ 324 := by
        exact_mod_cast (card_le_univ S).trans (histogram_card_le m)
      calc
        _ ≤ ∑ _ ∈ S, B := sum_le_sum fun h hh =>
          scaledHistogramWeight_le hm (fun hbal hrec => hgap (normalizedHistogramOverlap_isOverlap hm hbal)
            (normalizedSpectralHistogram_feasible hrec) (mem_filter.mp hh).2)
        _ = (#S : ℝ) * B := by simp [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb
    have hExp : B = Real.exp 82 * (30 * (m : ℝ) + 1) ^ 41 * Real.exp (-(η * 6) * m) := by
      have hL : 0 < 30 * (m : ℝ) + 1 := by positivity
      have he := Real.exp_nat_mul (Real.log (30 * (m : ℝ) + 1)) 41
      rw [Real.exp_log hL] at he
      simp only [Nat.cast_ofNat] at he
      dsimp only [B, N]
      push_cast
      rw [show (82 * (1 + 1 / 2 * Real.log (5 * (6 * (m : ℝ)) + 1)) - η * (6 * (m : ℝ))) =
        82 + (41 : ℝ) * Real.log (30 * (m : ℝ) + 1) + (-(η * 6) * m) by ring_nf,
        Real.exp_add, Real.exp_add, he]
    have h₆ : (6 * (m : ℝ) + 1) ^ 324 ≤ (7 * ((m : ℝ) + 1)) ^ 324 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) _
    have h₃₀ : (30 * (m : ℝ) + 1) ^ 41 ≤ (31 * ((m : ℝ) + 1)) ^ 41 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) _
    calc
      _ ≤ ((m : ℝ) + 1) ^ k * (((6 * (m : ℝ) + 1) ^ 324) * B) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((m : ℝ) + 1) ^ k * ((7 * ((m : ℝ) + 1)) ^ 324 *
          (Real.exp 82 * (31 * ((m : ℝ) + 1)) ^ 41 * Real.exp (-(η * 6) * m))) := by
        rw [hExp]
        gcongr
      _ = _ := by
        rw [show (365 : ℕ) = 324 + 41 by decide]
        simp only [C, mul_pow, pow_add]
        generalize (7 : ℝ) ^ 324 = c₇
        generalize (31 : ℝ) ^ 41 = c₃₁
        generalize (m : ℝ) + 1 = x
        ring

end QEDE060.DoubleRainbow
