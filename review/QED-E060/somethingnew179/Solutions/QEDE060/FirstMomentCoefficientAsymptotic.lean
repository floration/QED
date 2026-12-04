import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Solutions.QEDE060.RainbowCoefficient

/-!
# The coefficient estimate in Lemma 3.1

The vertex polynomial is `5 X (1 + X) (1 + X + X^2)`. After centering and
normalizing at `X = 1`, its characteristic function is real and factors into
a cosine and a normalized three-term Dirichlet kernel.
-/

open Filter MeasureTheory Polynomial
open scoped Real Topology

namespace OpenProblems.QEDE060.FirstMomentCoefficient

/-- The central coefficient of the rainbow vertex polynomial. -/
noncomputable def coefficient (m : ℕ) : ℤ := (rainbowVertexPolynomial ^ (2 * m)).coeff (5 * m)

theorem coefficient_eq (m : ℕ) :
    coefficient m = ((((X : ℤ[X]) + 1)^5 - X^5 - 1) ^ (2 * m)).coeff (5 * m) := by
  rw [coefficient, rainbowVertexPolynomial_eq]

/-- The local polynomial separates into a Bernoulli and a three-point factor. -/
theorem rainbowVertexPolynomial_factorization :
    rainbowVertexPolynomial = 5 * X * (1 + X) * (1 + X + X ^ 2) := by
  rw [rainbowVertexPolynomial_eq]
  ring

/-- The centered characteristic function at one vertex. -/
noncomputable def characteristic (t : ℝ) : ℝ :=
  Real.cos (t / 2) * ((1 + 2 * Real.cos t) / 3)

private theorem characteristic_eq_cosines (t : ℝ) :
    characteristic t = (2 * Real.cos (t / 2) + Real.cos (3 * t / 2)) / 3 := by
  have h : Real.cos (3 * t / 2) + Real.cos (t / 2) = 2 * Real.cos t * Real.cos (t / 2) := by
    calc
      _ = Real.cos (t + t / 2) + Real.cos (t - t / 2) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.cos_add, Real.cos_sub]; ring
  unfold characteristic
  nlinarith only [h]

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem phase_add (t u : ℝ) : phase (t + u) = phase t * phase u := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_nat_mul (t : ℝ) (n : ℕ) : phase ((n : ℝ) * t) = phase t ^ n := by
  rw [phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul, phase]

private theorem phase_cos (t : ℝ) : 2 * (Real.cos t : ℂ) = phase t + phase (-t) := by
  simpa only [phase, Complex.ofReal_cos, Complex.ofReal_neg] using Complex.two_cos (t : ℂ)

private theorem integral_phase_int (a : ℤ) :
    (∫ t in -Real.pi..Real.pi, phase ((a : ℝ) * t)) =
      if a = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [phase_zero, intervalIntegral.integral_const, two_mul]
  · have hc : (a : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ha) Complex.I_ne_zero
    have he (t : ℝ) : phase ((a : ℝ) * t) = Complex.exp (((a : ℂ) * Complex.I) * (t : ℂ)) := by
      simp only [phase, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring_nf
    simp_rw [he]
    rw [integral_exp_mul_complex hc, if_neg ha, Complex.ofReal_neg]
    have hπ : Complex.exp (((a : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((a : ℂ) * Complex.I) * (-(Real.pi : ℂ))) := by
      rw [show ((a : ℂ) * Complex.I) * (Real.pi : ℂ) =
        ((a : ℂ) * Complex.I) * (-(Real.pi : ℂ)) + (a : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hπ, sub_self, zero_div]

private theorem integral_fourier_extract (p : ℂ[X]) (k : ℕ) :
    (∫ t in -Real.pi..Real.pi, phase (-(k : ℝ) * t) * p.eval (phase t)) =
      (2 * Real.pi : ℂ) * p.coeff k := by
  have hterm (j : ℕ) (t : ℝ) :
      phase (-(k : ℝ) * t) * (p.coeff j * phase t ^ j) =
        p.coeff j * phase (((j : ℝ) - (k : ℝ)) * t) := by
    rw [← phase_nat_mul, mul_left_comm, ← phase_add]
    congr 2
    ring
  have hfreq (j : ℕ) : (∫ t in -Real.pi..Real.pi, phase (((j : ℝ) - (k : ℝ)) * t)) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.natCast_inj] using
      integral_phase_int ((j : ℤ) - (k : ℤ))
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, hfreq, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hk : k ∈ p.support
    · simp [hk, mul_comm]
    · simp [hk, Polynomial.notMem_support_iff.mp hk]
  · intro j _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

private noncomputable def vertexComplex : ℂ[X] := rainbowVertexPolynomial.map (Int.castRingHom ℂ)

private theorem vertexComplex_eval (t : ℝ) :
    vertexComplex.eval (phase t) = 30 * phase (5 * t / 2) * (characteristic t : ℂ) := by
  have hpoly : vertexComplex.eval (phase t) =
      5 * phase t + 10 * phase t ^ 2 + 10 * phase t ^ 3 + 5 * phase t ^ 4 := by
    simp only [vertexComplex, rainbowVertexPolynomial_eq, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have ha (u : ℝ) : phase (5 * t / 2) * (2 * (Real.cos u : ℂ)) =
      phase (5 * t / 2 + u) + phase (5 * t / 2 - u) := by
    rw [phase_cos, mul_add, ← phase_add, ← phase_add, sub_eq_add_neg]
  have h₁ := ha (t / 2)
  have h₂ := ha (3 * t / 2)
  rw [show 5 * t / 2 + t / 2 = (3 : ℝ) * t by ring,
    show 5 * t / 2 - t / 2 = (2 : ℝ) * t by ring] at h₁
  rw [show 5 * t / 2 + 3 * t / 2 = (4 : ℝ) * t by ring,
    show 5 * t / 2 - 3 * t / 2 = t by ring] at h₂
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, phase_nat_mul,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, phase_nat_mul] at h₁
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, phase_nat_mul] at h₂
  simp only [Nat.cast_ofNat] at h₁ h₂
  calc
    _ = 10 * (phase (5 * t / 2) * (2 * (Real.cos (t / 2) : ℂ))) +
        5 * (phase (5 * t / 2) * (2 * (Real.cos (3 * t / 2) : ℂ))) := by
      rw [h₁, h₂, hpoly]
      ring
    _ = _ := by
      rw [characteristic_eq_cosines, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      push_cast
      field_simp
      ring

private theorem centered_fourier_power (t : ℝ) (m : ℕ) :
    phase (-((5 * m : ℕ) : ℝ) * t) * (vertexComplex ^ (2 * m)).eval (phase t) =
      (30 : ℂ) ^ (2 * m) * ((characteristic t ^ (2 * m) : ℝ) : ℂ) := by
  rw [Polynomial.eval_pow, vertexComplex_eval, mul_pow, mul_pow, ← phase_nat_mul,
    Complex.ofReal_pow]
  have h : ((2 * m : ℕ) : ℝ) * (5 * t / 2) = ((5 * m : ℕ) : ℝ) * t := by push_cast; ring
  rw [h, ← mul_assoc, mul_left_comm, ← phase_add]
  rw [show -((5 * m : ℕ) : ℝ) * t + ((5 * m : ℕ) : ℝ) * t = 0 by ring, phase_zero, mul_one]

/-- Exact, real, normalized Fourier integral for the central coefficient. -/
theorem coefficient_integral (m : ℕ) :
    ((coefficient m : ℤ) : ℝ) / 30 ^ (2 * m) =
      (∫ t in -Real.pi..Real.pi, characteristic t ^ (2 * m)) / (2 * Real.pi) := by
  have h := integral_fourier_extract (vertexComplex ^ (2 * m)) (5 * m)
  simp_rw [centered_fourier_power] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at h
  have hc : (vertexComplex ^ (2 * m)).coeff (5 * m) = (coefficient m : ℂ) := by
    rw [vertexComplex, ← Polynomial.map_pow, Polynomial.coeff_map, coefficient]
    rfl
  rw [hc] at h
  have hre : 30 ^ (2 * m) * (∫ t in -Real.pi..Real.pi, characteristic t ^ (2 * m)) =
      2 * Real.pi * (coefficient m : ℝ) := by
    exact_mod_cast h
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linarith only [hre]

/-- Fourier extraction at an arbitrary degree keeps the phase from the centering shift. -/
theorem shifted_coefficient_integral (m d : ℕ) :
    (((rainbowVertexPolynomial ^ (2*m)).coeff d : ℤ) : ℂ) / (30 : ℂ)^(2*m) =
      (∫ t in -Real.pi..Real.pi,
        Complex.exp ((((((5*m : ℕ) : ℝ) - (d : ℝ)) * t : ℝ) : ℂ) * Complex.I) *
          ((characteristic t ^ (2*m) : ℝ) : ℂ)) / (2 * Real.pi : ℂ) := by
  have hphase (t : ℝ) : phase (-(d : ℝ) * t) * (vertexComplex ^ (2*m)).eval (phase t) =
      (30 : ℂ)^(2*m) * (phase ((((5*m : ℕ) : ℝ) - (d : ℝ)) * t) *
        ((characteristic t ^ (2*m) : ℝ) : ℂ)) := by
    calc
      _ = phase ((((5*m : ℕ) : ℝ) - (d : ℝ)) * t) *
          (phase (-((5*m : ℕ) : ℝ) * t) * (vertexComplex ^ (2*m)).eval (phase t)) := by
        rw [← mul_assoc, ← phase_add]
        congr 2
        ring
      _ = _ := by rw [centered_fourier_power]; ring
  have h := integral_fourier_extract (vertexComplex ^ (2*m)) d
  simp_rw [hphase] at h
  rw [intervalIntegral.integral_const_mul, vertexComplex, ← Polynomial.map_pow, Polynomial.coeff_map] at h
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  apply (div_eq_div_iff (pow_ne_zero _ (by norm_num)) hπ).2
  have hcast (z : ℤ) : (Int.castRingHom ℂ) z = (z : ℂ) := rfl
  simpa only [phase, mul_comm, hcast] using h.symm

private theorem sqrt_nat_tendsto : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem scaled_argument_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => x / Real.sqrt m) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp sqrt_nat_tendsto).const_mul x

private theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, mul_comm, div_mul_cancel₀ _ hx]

private theorem scaled_cos_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (Real.cos (x / Real.sqrt m) - 1)) atTop
      (𝓝 (-x ^ 2 / 2)) := by
  have hsmall := scaled_argument_tendsto (x / 2)
  have hsinc := (Real.continuous_sinc.tendsto 0).comp hsmall
  rw [Real.sinc_zero] at hsinc
  have h := (hsinc.pow 2).const_mul (-x ^ 2 / 2)
  simp only [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  let y := (x / 2) / Real.sqrt m
  have hy : x / Real.sqrt m = 2 * y := by unfold y; ring
  have hscale : (m : ℝ) * y ^ 2 = x ^ 2 / 4 := by
    rw [show y = (x / 2) / Real.sqrt m from rfl, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [Nat.cast_ne_zero.mpr hm.ne']
    ring
  change -x ^ 2 / 2 * Real.sinc y ^ 2 = (m : ℝ) * (Real.cos (x / Real.sqrt m) - 1)
  rw [hy, Real.cos_two_mul_eq_one_sub, sin_eq_mul_sinc y]
  rw [show (m : ℝ) * (1 - 2 * (y * Real.sinc y) ^ 2 - 1) =
    -2 * ((m : ℝ) * y ^ 2) * Real.sinc y ^ 2 by ring, hscale]
  ring

private theorem scaled_characteristic_linear_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (characteristic (x / Real.sqrt m) - 1)) atTop
      (𝓝 (-(11 / 24 : ℝ) * x ^ 2)) := by
  have h₁ := (scaled_cos_tendsto (x / 2)).const_mul (2 / 3)
  have h₃ := (scaled_cos_tendsto (3 * x / 2)).const_mul (1 / 3)
  have h := h₁.add h₃
  convert h using 1
  · funext m
    rw [characteristic_eq_cosines, show x / Real.sqrt m / 2 = (x / 2) / Real.sqrt m by ring,
      show 3 * (x / Real.sqrt m) / 2 = (3 * x / 2) / Real.sqrt m by ring]
    ring
  · congr 1; ring

/-- The rescaled characteristic power has the Gaussian limit with variance
`11/12` for the one-vertex count. -/
theorem scaled_characteristic_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => characteristic (x / Real.sqrt m) ^ (2 * m)) atTop
      (𝓝 (Real.exp (-(11 / 12 : ℝ) * x ^ 2))) := by
  have hcont : Continuous characteristic := by unfold characteristic; fun_prop
  have h₁ := (hcont.tendsto 0).comp (scaled_argument_tendsto x)
  have hzero : characteristic 0 = 1 := by norm_num [characteristic]
  rw [hzero] at h₁
  have hψ : Tendsto (fun m : ℕ => characteristic (x / Real.sqrt m) + 1) atTop (𝓝 2) := by
    simpa only [Function.comp_def, one_add_one_eq_two] using h₁.add_const 1
  have hf : Tendsto (fun m : ℕ => (m : ℝ) * (characteristic (x / Real.sqrt m) ^ 2 - 1)) atTop
      (𝓝 (-(11 / 12 : ℝ) * x ^ 2)) := by
    convert (scaled_characteristic_linear_tendsto x).mul hψ using 1
    · funext m
      ring
    · congr 1; ring
  have hcancel (y : ℝ) : 1 + (y - 1) = y := by ring
  simpa only [hcancel, pow_mul] using Real.tendsto_one_add_pow_exp_of_tendsto hf

/-- The Bernoulli factor supplies an integrable Gaussian bound after scaling. -/
theorem characteristic_abs_le (t : ℝ) (ht : |t| ≤ Real.pi) :
    |characteristic t| ≤ Real.exp (-(2 / Real.pi ^ 2) * (t / 2) ^ 2) := by
  have hnonneg : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp ht).1])
      (by linarith [(abs_le.mp ht).2])
  have hthird : |(1 + 2 * Real.cos t) / 3| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩
  have hhalf : |t / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.pi_pos]
  calc
    _ = Real.cos (t / 2) * |(1 + 2 * Real.cos t) / 3| := by
      rw [characteristic, abs_mul, abs_of_nonneg hnonneg]
    _ ≤ Real.cos (t / 2) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hthird hnonneg
    _ ≤ 1 - 2 / Real.pi ^ 2 * (t / 2) ^ 2 := Real.cos_le_one_sub_mul_cos_sq hhalf
    _ ≤ _ := by
      convert Real.add_one_le_exp (-(2 / Real.pi ^ 2) * (t / 2) ^ 2) using 1
      ring

/-- The scaled integrand, extended by zero off its integration interval. -/
noncomputable def scaledCharacteristic (m : ℕ) : ℝ → ℝ :=
  (Set.Icc (-(Real.pi * Real.sqrt m)) (Real.pi * Real.sqrt m)).indicator
    (fun x => characteristic (x / Real.sqrt m) ^ (2 * m))

/-- The same Gaussian dominates every positive-index scaled integrand. -/
theorem scaledCharacteristic_dominated {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖scaledCharacteristic m x‖ ≤ Real.exp (-(1 / Real.pi ^ 2) * x ^ 2) := by
  let r := Real.sqrt (m : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hr2 : r ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  by_cases hx : x ∈ Set.Icc (-(Real.pi * r)) (Real.pi * r)
  · have hsmall : |x / r| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact abs_le.2 hx
    have hb := pow_le_pow_left₀ (abs_nonneg _) (characteristic_abs_le (x / r) hsmall) (2 * m)
    have he : (((2 * m : ℕ) : ℝ) * (-(2 / Real.pi ^ 2) * (x / r / 2) ^ 2)) =
        -(1 / Real.pi ^ 2) * x ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← hr2]
      field_simp [hr.ne', Real.pi_ne_zero]
    change ‖(Set.Icc (-(Real.pi * r)) (Real.pi * r)).indicator
      (fun x => characteristic (x / r) ^ (2 * m)) x‖ ≤ _
    rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_pow]
    exact hb.trans_eq (by rw [← Real.exp_nat_mul, he])
  · change ‖(Set.Icc (-(Real.pi * r)) (Real.pi * r)).indicator
      (fun x => characteristic (x / r) ^ (2 * m)) x‖ ≤ _
    rw [Set.indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

/-- The zero extension has the same pointwise Gaussian limit. -/
theorem scaledCharacteristic_pointwise (x : ℝ) :
    Tendsto (fun m => scaledCharacteristic m x) atTop (𝓝 (Real.exp (-(11 / 12 : ℝ) * x ^ 2))) := by
  have hrad : Tendsto (fun m : ℕ => Real.pi * Real.sqrt m) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos sqrt_nat_tendsto
  apply (scaled_characteristic_tendsto x).congr'
  filter_upwards [hrad.eventually (eventually_ge_atTop |x|)] with m hm
  have hx : x ∈ Set.Icc (-(Real.pi * Real.sqrt m)) (Real.pi * Real.sqrt m) := abs_le.mp hm
  unfold scaledCharacteristic
  rw [Set.indicator_of_mem hx]

private theorem scaledCharacteristic_measurable (m : ℕ) : Measurable (scaledCharacteristic m) := by
  unfold scaledCharacteristic
  apply Measurable.indicator _ measurableSet_Icc
  apply Continuous.measurable
  unfold characteristic
  fun_prop

private theorem scaledCharacteristic_integral_tendsto :
    Tendsto (fun m => ∫ x, scaledCharacteristic m x) atTop
      (𝓝 (∫ x : ℝ, Real.exp (-(11 / 12 : ℝ) * x ^ 2))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ =>
    Real.exp (-(1 / Real.pi ^ 2) * x ^ 2))
  · exact Eventually.of_forall fun m => (scaledCharacteristic_measurable m).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact Eventually.of_forall (scaledCharacteristic_dominated hm)
  · exact integrable_exp_neg_mul_sq (by positivity)
  · exact Eventually.of_forall scaledCharacteristic_pointwise

private theorem integral_scaledCharacteristic {m : ℕ} (hm : 0 < m) :
    (∫ x, scaledCharacteristic m x) =
      Real.sqrt m * (∫ t in -Real.pi..Real.pi, characteristic t ^ (2 * m)) := by
  let r := Real.sqrt (m : ℝ)
  let f (t : ℝ) := characteristic t ^ (2 * m)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hp : 0 ≤ Real.pi * r := mul_nonneg Real.pi_pos.le hr.le
  change (∫ x, (Set.Icc (-(Real.pi * r)) (Real.pi * r)).indicator (fun x => f (x / r)) x) = _
  rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -(Real.pi * r) ≤ Real.pi * r),
    intervalIntegral.integral_comp_div f hr.ne']
  simp only [neg_div, mul_div_cancel_right₀ _ hr.ne', smul_eq_mul, r, f]

private theorem gaussian_normalizing_constant :
    Real.sqrt (Real.pi / (11 / 12)) / (2 * Real.pi) = Real.sqrt (3 / (11 * Real.pi)) := by
  calc
    _ = Real.sqrt ((Real.pi / (11 / 12)) / (2 * Real.pi) ^ 2) := by
      symm
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    _ = _ := by congr 1; field_simp [Real.pi_ne_zero]; norm_num

/-- The normalized central coefficient converges to the Gaussian constant
`√(3 / (11π))` when one colour class contains `2 * m` vertices. -/
theorem coefficient_scaled_tendsto :
    Tendsto (fun m : ℕ => Real.sqrt m * ((coefficient m : ℝ) / 30 ^ (2 * m))) atTop
      (𝓝 (Real.sqrt (3 / (11 * Real.pi)))) := by
  have h := scaledCharacteristic_integral_tendsto.div_const (2 * Real.pi)
  rw [integral_gaussian, gaussian_normalizing_constant] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [integral_scaledCharacteristic hm, coefficient_integral]
  ring

open scoped Asymptotics

/-- The coefficient asymptotic in Díaz et al., Lemma 3.1, with `n = 6 * m`. -/
theorem coefficient_asymptotic :
    (fun m : ℕ => (coefficient m : ℝ)) ~[atTop]
      (fun m : ℕ => 30 ^ (2 * m) / Real.sqrt m * Real.sqrt (3 / (11 * Real.pi))) := by
  have hc : 0 < Real.sqrt (3 / (11 * Real.pi)) := Real.sqrt_pos.2 (by positivity)
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
  · have h := coefficient_scaled_tendsto.div_const (Real.sqrt (3 / (11 * Real.pi)))
    rw [div_self hc.ne'] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hs : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
    simp only [Pi.div_apply]
    field_simp [hs, hc.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact (mul_pos (div_pos (by positivity) (Real.sqrt_pos.2 (by exact_mod_cast hm))) hc).ne'

end OpenProblems.QEDE060.FirstMomentCoefficient
