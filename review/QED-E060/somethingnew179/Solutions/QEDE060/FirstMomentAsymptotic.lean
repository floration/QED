import Mathlib.Analysis.SpecialFunctions.Stirling
import Solutions.QEDE060.BalancedFirstMoment
import Solutions.QEDE060.FirstMomentCoefficientAsymptotic

/-! Combining the rainbow coefficient and Stirling's formula gives (2.4). -/

open Filter
open scoped Asymptotics Nat Real

namespace OpenProblems.QEDE060.BalancedFirstMoment

open FirstMomentCoefficient

private noncomputable def fact (k m : ℕ) : ℝ := ((k * m)! : ℕ)

private noncomputable def stirling (k m : ℕ) : ℝ :=
  Real.sqrt (2 * (k * m : ℕ) * Real.pi) * ((k * m : ℕ) / Real.exp 1) ^ (k * m)

private noncomputable def coefficientApprox (m : ℕ) : ℝ :=
  30 ^ (2 * m) / Real.sqrt m * Real.sqrt (3 / (11 * Real.pi))

private noncomputable def mean (m : ℕ) : ℝ :=
  (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ))

private theorem mean_eq_real_factorials (m : ℕ) :
    mean m = fact 6 m / fact 2 m ^ 3 * ((coefficient m : ℝ) ^ 3 * fact 5 m ^ 3) *
      (2 ^ (15 * m) * fact 15 m) / fact 30 m := by
  have hd₁ : ((2 * m)!) ^ 3 ∣ (6 * m)! := by
    refine ⟨Nat.card (Colouring m), ?_⟩
    exact (card_colouring_mul m).symm.trans (mul_comm _ _)
  have he : Fintype.card (Fin (6 * m) × Fin 5) = 2 * (15 * m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hd₂ : 2 ^ (15 * m) * (15 * m)! ∣ (30 * m)! := by
    refine ⟨Nat.card (PerfectPairing (Fin (6 * m) × Fin 5)), ?_⟩
    have h := PerfectPairing.card_mul_eq_factorial he
    rw [show 2 * (15 * m) = 30 * m by omega] at h
    exact h.symm.trans (mul_comm _ _)
  rw [mean, mean_count_coefficient, ← coefficient_eq, Nat.cast_div_charZero hd₁,
    Nat.cast_div_charZero hd₂]
  simp only [fact, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_div_eq_mul_div]

private theorem fact_asymptotic (k : ℕ) (hk : 0 < k) : fact k ~[atTop] stirling k := by
  have h := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (tendsto_id.const_mul_atTop' hk)
  exact h

private noncomputable def stirlingMean (m : ℕ) : ℝ :=
  stirling 6 m / stirling 2 m ^ 3 * (coefficientApprox m ^ 3 * stirling 5 m ^ 3) *
    (2 ^ (15 * m) * stirling 15 m) / stirling 30 m

private theorem mean_asymptotic_stirlingMean : mean ~[atTop] stirlingMean := by
  have h₂ := (fact_asymptotic 2 (by decide)).pow 3
  have h₅ := (fact_asymptotic 5 (by decide)).pow 3
  have h₆ := fact_asymptotic 6 (by decide)
  have h₁₅ := fact_asymptotic 15 (by decide)
  have h₃₀ := fact_asymptotic 30 (by decide)
  have hc : (fun m => (coefficient m : ℝ)) ~[atTop] coefficientApprox := coefficient_asymptotic
  have hp : (fun m : ℕ => (2 : ℝ) ^ (15 * m)) ~[atTop]
      (fun m : ℕ => (2 : ℝ) ^ (15 * m)) := .refl
  have h := ((h₆.div h₂).mul ((hc.pow 3).mul h₅) |>.mul (hp.mul h₁₅)).div h₃₀
  exact h.congr_left (Eventually.of_forall fun m => (mean_eq_real_factorials m).symm)

private theorem stirling_split (k m : ℕ) : stirling k m =
    (Real.sqrt (2 * k * Real.pi) * Real.sqrt m) *
      (((k : ℝ) * ((m : ℝ) / Real.exp 1)) ^ k) ^ m := by
  unfold stirling
  rw [Nat.cast_mul, pow_mul, ← Real.sqrt_mul (by positivity)]
  congr 2 <;> ring

private theorem split_power_products (a b c d e f p q r s t u v : ℝ) (m : ℕ) :
    (a * p ^ m / (b * q ^ m) ^ 3) * ((c * r ^ m) ^ 3 * (d * s ^ m) ^ 3) *
      (t ^ m * (e * u ^ m)) / (f * v ^ m) =
    (a / b ^ 3 * (c ^ 3 * d ^ 3) * e / f) *
      (p / q ^ 3 * (r ^ 3 * s ^ 3) * (t * u) / v) ^ m := by
  simp only [mul_pow, pow_right_comm q m 3, pow_right_comm r m 3,
    pow_right_comm s m 3, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mean_base_eq (r : ℝ) (hr : r ≠ 0) :
    (6 * r) ^ 6 / ((2 * r) ^ 2) ^ 3 *
      (((30 : ℝ) ^ 2) ^ 3 * ((5 * r) ^ 5) ^ 3) *
      ((2 : ℝ) ^ 15 * (15 * r) ^ 15) / (30 * r) ^ 30 = (25 / 24 : ℝ) ^ 3 := by
  field_simp [hr]
  ring

private theorem prefactor_cancel (a b c d e f w : ℝ) (hb : b ≠ 0) (hf : f ≠ 0) (hw : w ≠ 0) :
    a * w / (b * w) ^ 3 * ((c / w) ^ 3 * (d * w) ^ 3) * (e * w) / (f * w) =
      (a * c ^ 3 * d ^ 3 * e / (b ^ 3 * f)) / w ^ 2 := by
  field_simp [hb, hf, hw]

private theorem sq_sqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : ((Real.sqrt x) ^ k) ^ 2 = x ^ k := by
  rw [pow_right_comm, Real.sq_sqrt hx]

private theorem prefactor_eq :
    Real.sqrt (12 * Real.pi) * Real.sqrt (3 / (11 * Real.pi)) ^ 3 *
      Real.sqrt (10 * Real.pi) ^ 3 * Real.sqrt (30 * Real.pi) /
      (Real.sqrt (4 * Real.pi) ^ 3 * Real.sqrt (60 * Real.pi)) =
    45 * Real.sqrt 5 / (22 * Real.pi * Real.sqrt 11) := by
  have hsq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
    (mul_self_inj_of_nonneg ha hb).mp (by simpa only [pow_two] using h)
  apply hsq (by positivity) (by positivity)
  simp (disch := positivity) only [div_pow, mul_pow, sq_sqrt_pow, Real.sq_sqrt]
  field_simp [Real.pi_ne_zero]
  norm_num

private theorem stirlingMean_eq {m : ℕ} (hm : 0 < m) :
    stirlingMean m = 45 * Real.sqrt 5 / (22 * Real.pi * Real.sqrt 11 * m) * (25 / 24) ^ (3 * m) := by
  let w := Real.sqrt (m : ℝ)
  let r := (m : ℝ) / Real.exp 1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : w ≠ 0 := (Real.sqrt_pos.2 hm').ne'
  have hr : r ≠ 0 := (div_pos hm' (Real.exp_pos _)).ne'
  have hcoef : coefficientApprox m = (Real.sqrt (3 / (11 * Real.pi)) / w) * ((30 : ℝ) ^ 2) ^ m := by
    unfold coefficientApprox
    rw [pow_mul]
    unfold w
    ring
  simp only [stirlingMean, stirling_split, hcoef, show (2 : ℝ) ^ (15 * m) = ((2 : ℝ)^15)^m by rw [pow_mul],
    Nat.cast_ofNat]
  change _ = _
  rw [split_power_products, mean_base_eq r hr, ← pow_mul]
  rw [prefactor_cancel _ _ _ _ _ _ w (by positivity) (by positivity) hw,
    show w ^ 2 = (m : ℝ) from Real.sq_sqrt hm'.le]
  have h := prefactor_eq
  norm_num at h ⊢
  rw [h]
  ring

/-- The expected number of balanced locally rainbow colourings, asymptotically
as in (2.4) for `n = 6 * m`. -/
theorem mean_count_asymptotic :
    (fun m : ℕ => (Pairing.experimentMulSix m).mean
      (fun p => (p.balancedRainbowColourings.ncard : ℝ))) ~[atTop]
    (fun m : ℕ => 45 * Real.sqrt 5 / (22 * Real.pi * Real.sqrt 11 * m) * (25 / 24) ^ (3 * m)) := by
  apply mean_asymptotic_stirlingMean.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm using stirlingMean_eq hm

end OpenProblems.QEDE060.BalancedFirstMoment
