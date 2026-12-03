import Solutions.QEDE060.BalancedSecondMoment
import Solutions.QEDE060.CoarseStirling

/-!
# A logarithmic bound for each second-moment histogram

The multinomial supplies the denominator factorials. Their Stirling
remainders reduce the weight, so only the numerator remainders enter the
upper bound.
-/

open Finset
open scoped Nat

namespace QEDE060.DoubleRainbow

variable {m : ℕ}

private theorem histogramCount_total (h : JointHistogram m) :
    ∑ l : JointLabel, histogramCount h l = 6 * m :=
  h.property.trans (Fintype.card_fin _)

private theorem histogramWeightProduct_pos (h : JointHistogram m) :
    0 < ∏ l : JointLabel, spectrumWeight l.2 ^ histogramCount h l :=
  prod_pos fun l _ => pow_pos (spectrumWeight_pos l.2) _

private theorem histogramMatchingProduct_pos (h : JointHistogram m) :
    0 < ∏ k : EdgeColours, (histogramMatchingMass h k)! :=
  prod_pos fun k _ => Nat.factorial_pos (histogramMatchingMass h k)

private theorem histogramSecondMomentTerm_pos {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    0 < histogramSecondMomentTerm h := by
  rw [histogramSecondMomentTerm, if_pos hb, if_pos hr]
  exact Nat.mul_pos (histogramWeightProduct_pos h) (histogramMatchingProduct_pos h)

theorem histogramWeight_pos {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    0 < Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h :=
  Nat.mul_pos (Nat.multinomial_pos _ _) (histogramSecondMomentTerm_pos hb hr)

private theorem log_histogram_multinomial (h : JointHistogram m) :
    Real.log (Nat.multinomial univ (histogramCount h) : ℝ) =
      Real.log ((6 * m : ℕ)! : ℝ) - ∑ l : JointLabel, Real.log ((histogramCount h l)! : ℝ) := by
  have hspec := congrArg (fun x : ℕ => (x : ℝ)) (Nat.multinomial_spec univ (histogramCount h))
  simp only [Nat.cast_mul, Nat.cast_prod, histogramCount_total] at hspec
  have hFactor (l : JointLabel) : ((histogramCount h l)! : ℝ) ≠ 0 := by positivity
  have hMulti : (Nat.multinomial univ (histogramCount h) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hlog := congrArg Real.log hspec
  rw [Real.log_mul (prod_ne_zero_iff.mpr fun l _ => hFactor l) hMulti,
    Real.log_prod (fun l _ => hFactor l)] at hlog
  linarith only [hlog]

private theorem log_histogram_weight_product (h : JointHistogram m) :
    Real.log (↑(∏ l : JointLabel, spectrumWeight l.2 ^ histogramCount h l : ℕ) : ℝ) =
      ∑ l : JointLabel, (histogramCount h l : ℝ) * Real.log (spectrumWeight l.2 : ℝ) := by
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun l _ => pow_ne_zero _ (factorSpectrumWeight_pos l.2).ne')]
  simp only [Real.log_pow]

private theorem log_histogram_matching_product (h : JointHistogram m) :
    Real.log (↑(∏ k : EdgeColours, (histogramMatchingMass h k)! : ℕ) : ℝ) =
      ∑ k : EdgeColours, Real.log ((histogramMatchingMass h k)! : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod (fun _ _ => by positivity)]

/-- Exact logarithmic decomposition of a positive second-moment term. -/
theorem log_histogram_weight_decompose {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    Real.log (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) =
      Real.log ((6 * m : ℕ)! : ℝ) - (∑ l : JointLabel, Real.log ((histogramCount h l)! : ℝ)) +
      (∑ l : JointLabel, (histogramCount h l : ℝ) * Real.log (spectrumWeight l.2 : ℝ)) +
      ∑ k : EdgeColours, Real.log ((histogramMatchingMass h k)! : ℝ) := by
  have hMulti : (Nat.multinomial univ (histogramCount h) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hTerm : (histogramSecondMomentTerm h : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (histogramSecondMomentTerm_pos hb hr).ne'
  have hWeight : (↑(∏ l : JointLabel, spectrumWeight l.2 ^ histogramCount h l : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (histogramWeightProduct_pos h).ne'
  have hMatch : (↑(∏ k : EdgeColours, (histogramMatchingMass h k)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (histogramMatchingProduct_pos h).ne'
  rw [Nat.cast_mul, Real.log_mul hMulti hTerm, log_histogram_multinomial,
    histogramSecondMomentTerm, if_pos hb, if_pos hr, Nat.cast_mul, Real.log_mul hWeight hMatch,
    log_histogram_weight_product, log_histogram_matching_product]
  ring

private theorem spectrumCount_le_five (s : FactorSpectrum) (i : Fin 4) :
    spectrumCount s i ≤ 5 := by
  rw [← spectrumCount_sum s]
  exact single_le_sum (fun j _ => Nat.zero_le (spectrumCount s j)) (mem_univ i)

theorem histogramMatchingMass_le (h : JointHistogram m) (k : EdgeColours) :
    histogramMatchingMass h k ≤ 5 * (6 * m) := by
  unfold histogramMatchingMass
  split
  · unfold histogramEdgeMass
    split
    · calc
        _ ≤ ∑ l : JointLabel, histogramCount h l * 5 := by
          apply sum_le_sum
          intro l _
          apply Nat.mul_le_mul_left
          split
          · exact spectrumCount_le_five _ _
          · exact Nat.zero_le 5
        _ = _ := by rw [← sum_mul, histogramCount_total, mul_comm]
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The main term in a logarithmic factorial approximation. -/
noncomputable def logFactorialMain (z : ℕ) : ℝ := (z : ℝ) * Real.log (z : ℝ) - z

private theorem log_factorial_eq_main_add_remainder (z : ℕ) :
    Real.log (z ! : ℝ) = logFactorialMain z + logFactorialRemainder z := by
  unfold logFactorialMain logFactorialRemainder
  ring

/-- The histogram logarithm with each factorial replaced by its main term. -/
noncomputable def histogramLogMain (h : JointHistogram m) : ℝ :=
  logFactorialMain (6 * m) - (∑ l : JointLabel, logFactorialMain (histogramCount h l)) +
    (∑ l : JointLabel, (histogramCount h l : ℝ) * Real.log (spectrumWeight l.2 : ℝ)) +
    ∑ k : EdgeColours, logFactorialMain (histogramMatchingMass h k)

/-- The upper error uses one multinomial numerator and 81 possible
directed matching factorials. -/
theorem log_histogram_weight_le_stirling {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    Real.log (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) ≤
      histogramLogMain h + 82 * (1 + (1 / 2 : ℝ) * Real.log ((5 * (6 * m) : ℕ) + 1)) := by
  let c : ℝ := 1 + (1 / 2 : ℝ) * Real.log ((5 * (6 * m) : ℕ) + 1)
  have hSize : 6 * m ≤ 5 * (6 * m) := by omega
  have hMain : logFactorialRemainder (6 * m) ≤ c := logFactorialRemainder_le_of_le hSize
  have hMatching : (∑ k : EdgeColours, logFactorialRemainder (histogramMatchingMass h k)) ≤ 81 * c := by
    calc
      _ ≤ ∑ _ : EdgeColours, c :=
        sum_le_sum fun k _ => logFactorialRemainder_le_of_le (histogramMatchingMass_le h k)
      _ = _ := by norm_num [sum_const, nsmul_eq_mul, Fintype.card_prod]
  have hMultinomial : 0 ≤ ∑ l : JointLabel, logFactorialRemainder (histogramCount h l) :=
    sum_nonneg fun l _ => logFactorialRemainder_nonneg _
  change _ ≤ histogramLogMain h + 82 * c
  rw [log_histogram_weight_decompose hb hr]
  simp_rw [log_factorial_eq_main_add_remainder, sum_add_distrib, histogramLogMain]
  linarith only [hMain, hMatching, hMultinomial]

end QEDE060.DoubleRainbow
