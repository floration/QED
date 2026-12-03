import Solutions.QEDE060.ActualSpectralHessian
import Solutions.QEDE060.CycleParameters
import Solutions.QEDE060.FirstMomentAsymptotic
import Solutions.QEDE060.HistogramTail
import Solutions.QEDE060.MatrixGaussian

/-!
# Scalar normalization of the second moment

Stirling's formula for the number of pairings and the first-moment estimate
turn the Laplace limit on the spectral lattice into the small-subgraph
conditioning constant.
-/

open Filter
open OpenProblems.QEDE060
open scoped Asymptotics Nat Real Topology

namespace QEDE060.SecondMomentConstants

open DoubleRainbow

noncomputable def pairingCount (m : ℕ) : ℝ := Fintype.card (Pairing (6 * m))

private noncomputable def fact (k m : ℕ) : ℝ := ((k * m)! : ℕ)

private noncomputable def stirling (k m : ℕ) : ℝ :=
  Real.sqrt (2 * (k * m : ℕ) * Real.pi) * ((k * m : ℕ) / Real.exp 1) ^ (k * m)

private theorem pairingCount_exact (m : ℕ) :
    pairingCount m = fact 30 m / (2 ^ (15 * m) * fact 15 m) := by
  have hc : Fintype.card (Fin (6 * m) × Fin 5) = 2 * (15 * m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hp := PerfectPairing.card_mul_eq_factorial hc
  rw [Nat.card_eq_fintype_card, show 2 * (15 * m) = 30 * m by omega] at hp
  have h := congrArg (fun z : ℕ => (z : ℝ)) hp
  push_cast at h
  rw [← Fintype.card_congr (Pairing.equivPerfect (6 * m))] at h
  unfold pairingCount fact
  exact (eq_div_iff (by positivity)).mpr h

private theorem fact_asymptotic (k : ℕ) (hk : 0 < k) : fact k ~[atTop] stirling k :=
  Stirling.factorial_isEquivalent_stirling.comp_tendsto (tendsto_id.const_mul_atTop' hk)

noncomputable def pairingScale (m : ℕ) : ℝ :=
  ((30 * m : ℕ) / Real.exp 1) ^ (15 * m)

private theorem pairing_stirling_eq {m : ℕ} (hm : 0 < m) :
    stirling 30 m / (2 ^ (15 * m) * stirling 15 m) =
      Real.sqrt 2 * pairingScale m := by
  let a := (15 * m : ℕ) / Real.exp 1
  let n := 15 * m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 2 * (15 * m : ℕ) * Real.pi := by positivity
  have hpow : 30 * m = n + n := by dsimp [n]; omega
  have hb' : (2 * (30 * m : ℕ) * Real.pi : ℝ) = 2 * (2 * (15 * m : ℕ) * Real.pi) := by
    push_cast
    ring
  have hbase : ((30 * m : ℕ) / Real.exp 1 : ℝ) = 2 * a := by
    dsimp [a]
    push_cast
    ring
  unfold stirling pairingScale
  rw [hb', hbase, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hpow]
  change Real.sqrt 2 * Real.sqrt (2 * (15 * m : ℕ) * Real.pi) * (2 * a) ^ (n + n) /
      (2 ^ n * (Real.sqrt (2 * (15 * m : ℕ) * Real.pi) * a ^ n)) =
    Real.sqrt 2 * (2 * a) ^ n
  rw [pow_add, mul_pow (2 : ℝ) a]
  field_simp [ha.ne', (Real.sqrt_pos.2 hb).ne']

/-- Stirling equivalents for the denominator in the pairing model. -/
theorem pairingCount_asymptotic :
    pairingCount ~[atTop] (fun m => Real.sqrt 2 * pairingScale m) := by
  have hp : (fun m : ℕ => (2 : ℝ) ^ (15 * m)) ~[atTop]
      (fun m : ℕ => (2 : ℝ) ^ (15 * m)) := .refl
  have h := (fact_asymptotic 30 (by decide)).div (hp.mul (fact_asymptotic 15 (by decide)))
  apply (h.congr_left (Eventually.of_forall fun m => (pairingCount_exact m).symm)).congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm using pairing_stirling_eq hm

theorem uniformLogValue_sub :
    uniformLogValue - (5 / 2 : ℝ) * Real.log 5 = Real.log (25 / 24) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h : Real.log (25 / 24 : ℝ) =
      Real.log 900 - (5 * Real.log 2 + 3 * Real.log 3) := by
    rw [show (25 / 24 : ℝ) = 900 / (2 ^ 5 * 3 ^ 3) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    simp [Real.log_pow]
  rw [uniformLogValue, h4, h9, h]
  ring

private theorem exponentialScale_div_pairingScale {m : ℕ} (hm : 0 < m) :
    secondMomentExponentialScale m / pairingScale m = (25 / 24 : ℝ) ^ (6 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log ((30 * m : ℕ) / Real.exp 1) =
      Real.log (6 * m : ℕ) - 1 + Real.log 5 := by
    rw [show ((30 * m : ℕ) : ℝ) = (6 * m : ℕ) * 5 by push_cast; ring]
    rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_mul (by positivity) (by norm_num),
      Real.log_exp]
    ring
  rw [secondMomentExponentialScale, pairingScale, ← Real.exp_log (show
    (0 : ℝ) < (30 * m : ℕ) / Real.exp 1 by positivity), ← Real.exp_nat_mul, ← Real.exp_sub]
  rw [← Real.exp_log (show (0 : ℝ) < 25 / 24 by norm_num), ← Real.exp_nat_mul, hlog,
    ← uniformLogValue_sub]
  congr 1
  push_cast
  ring

/-- The common second-moment exponential divided by the number of pairings. -/
theorem exponentialScale_over_pairings_asymptotic :
    (fun m => secondMomentExponentialScale m / pairingCount m) ~[atTop]
      (fun m => (25 / 24 : ℝ) ^ (6 * m) / Real.sqrt 2) := by
  have h := ((Asymptotics.IsEquivalent.refl :
    secondMomentExponentialScale ~[atTop] secondMomentExponentialScale).div pairingCount_asymptotic)
  apply h.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change secondMomentExponentialScale m / (Real.sqrt 2 * pairingScale m) = _
  rw [mul_comm (Real.sqrt 2), ← div_div, exponentialScale_div_pairingScale hm]

noncomputable def firstConstant : ℝ := 45 * Real.sqrt 5 / (22 * Real.pi * Real.sqrt 11)

noncomputable def uniformAmplitude : ℝ := (2 : ℝ)^90 * 3^558 * 5^171

noncomputable def laplaceConstant : ℝ :=
  uniformAmplitude / (Real.sqrt ActualSpectralHessian.H.det * (2 * Real.pi)^2)


/-- The uniform Stirling amplitude times the Gaussian integral is exactly
the constant needed by the scaled histogram limit. -/
theorem amplitude_mul_gaussian :
    ((2 : ℝ)^90 * 3^558 * 5^171 / (Real.sqrt (2 * Real.pi))^305) *
      (∫ x, matrixGaussian ActualSpectralHessian.H x) = laplaceConstant := by
  let s := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < Real.sqrt ActualSpectralHessian.H.det := by
    apply Real.sqrt_pos.2
    rw [ActualSpectralHessian.H_det]
    positivity
  rw [integral_matrixGaussian ActualSpectralHessian.H_posDef, Fintype.card_fin]
  change uniformAmplitude / s^305 * (s^301 / Real.sqrt ActualSpectralHessian.H.det) = _
  have hs4 : s^4 = (2 * Real.pi)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    rw [show s^2 = 2 * Real.pi from Real.sq_sqrt (by positivity)]
  rw [laplaceConstant, show (305 : ℕ) = 301 + 4 by decide, pow_add, hs4]
  field_simp [hs.ne', hd.ne', Real.pi_ne_zero]

set_option exponentiation.threshold 3000 in
theorem scalar_limit_eq :
    laplaceConstant / (Real.sqrt 2 * 36 * firstConstant^2) = Real.exp cycleCorrectionSum := by
  have hd : 0 < ActualSpectralHessian.H.det := by
    rw [ActualSpectralHessian.H_det]
    positivity
  have hpos : 0 < laplaceConstant / (Real.sqrt 2 * 36 * firstConstant^2) := by
    unfold laplaceConstant uniformAmplitude firstConstant
    positivity
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
    (mul_self_inj_of_nonneg ha hb).mp (by simpa only [pow_two] using h)
  apply hi hpos.le (Real.exp_pos _).le
  rw [exp_cycleCorrectionSum_sq]
  unfold laplaceConstant uniformAmplitude firstConstant
  simp (disch := positivity) only [div_pow, mul_pow,
    Real.sq_sqrt hd.le, Real.sq_sqrt]
  rw [ActualSpectralHessian.H_det]
  field_simp [Real.pi_ne_zero]
  ring

noncomputable def firstMoment (m : ℕ) : ℝ :=
  (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ))

noncomputable def secondMoment (m : ℕ) : ℝ :=
  (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ)^2)

noncomputable def scaledHistogramSum (m : ℕ) : ℝ :=
  ∑ h : JointHistogram m, scaledHistogramWeight h

theorem secondMoment_eq_scaled (m : ℕ) :
    secondMoment m = scaledHistogramSum m * (secondMomentExponentialScale m / pairingCount m) := by
  unfold secondMoment
  rw [mean_count_squared_histogram]
  unfold scaledHistogramSum scaledHistogramWeight
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hpos : 0 < secondMomentExponentialScale m := Real.exp_pos _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']
  rfl

private noncomputable def firstApprox (m : ℕ) : ℝ :=
  (firstConstant / m) * (25 / 24 : ℝ) ^ (3 * m)

private theorem firstMoment_equivalent : firstMoment ~[atTop] firstApprox := by
  apply BalancedFirstMoment.mean_count_asymptotic.congr_right
  exact Eventually.of_forall (fun m => by unfold firstApprox firstConstant; ring)

private theorem firstApprox_pos {m : ℕ} (hm : 0 < m) : 0 < firstApprox m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold firstApprox firstConstant
  positivity

private theorem secondMoment_scalar_decomposition {m : ℕ} (hm : 0 < m) :
    secondMoment m / (firstMoment m)^2 =
      (((6 * m : ℕ) : ℝ)^2 * scaledHistogramSum m *
        ((secondMomentExponentialScale m / pairingCount m) /
          ((25 / 24 : ℝ) ^ (6 * m) / Real.sqrt 2))) /
      (firstMoment m / firstApprox m)^2 / (Real.sqrt 2 * 36 * firstConstant^2) := by
  rw [secondMoment_eq_scaled]
  by_cases hμ : firstMoment m = 0
  · simp [hμ]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < firstConstant := by unfold firstConstant; positivity
  have ha : 0 < ((25 / 24 : ℝ) ^ (3 * m)) := by positivity
  have hpow : (25 / 24 : ℝ) ^ (6 * m) = ((25 / 24 : ℝ) ^ (3 * m))^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow]
  simp only [firstApprox, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hμ, hm'.ne', hc.ne', ha.ne']
  ring

/-- The second-moment local limit supplies exactly the normalized moment
required by small-subgraph conditioning. -/
theorem normalized_second_moment
    (hloc : Tendsto (fun m : ℕ => ((6 * m : ℕ) : ℝ)^2 * scaledHistogramSum m)
      atTop (𝓝 laplaceConstant)) :
    Tendsto (fun m => secondMoment m / (firstMoment m)^2) atTop (𝓝 (Real.exp cycleCorrectionSum)) := by
  have hμ : Tendsto (fun m => firstMoment m / firstApprox m) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm using (firstApprox_pos hm).ne')).mp
        firstMoment_equivalent
  have hP : Tendsto (fun m => (secondMomentExponentialScale m / pairingCount m) /
      ((25 / 24 : ℝ) ^ (6 * m) / Real.sqrt 2)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun m => by positivity)).mp
      exponentialScale_over_pairings_asymptotic
  have h := (((hloc.mul hP).div (hμ.pow 2) (by norm_num)).div_const
    (Real.sqrt 2 * 36 * firstConstant^2))
  simp only [mul_one, one_pow, div_one, scalar_limit_eq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact (secondMoment_scalar_decomposition hm).symm

end QEDE060.SecondMomentConstants
