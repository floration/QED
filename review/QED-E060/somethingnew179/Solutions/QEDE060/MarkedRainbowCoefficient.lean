import Mathlib.Algebra.BigOperators.Field
import Solutions.QEDE060.FirstMomentCoefficientAsymptotic

/-!
# Shifted and marked rainbow coefficients

A fixed degree shift adds a phase of modulus one to the centred Fourier
integral. It converges to one at the Gaussian scale. Thus fixed local
changes to the vertex factors contribute only their values at one.
-/

open Filter MeasureTheory Polynomial
open scoped Real Topology

namespace OpenProblems.QEDE060.MarkedRainbowCoefficient

open FirstMomentCoefficient

/-- A fixed signed displacement from the central degree. -/
noncomputable def shiftedCoefficient (r : ℤ) (m : ℕ) : ℤ :=
  (rainbowVertexPolynomial ^ (2*m)).coeff (Int.toNat (5*(m : ℤ)+r))

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private noncomputable def integrand (r : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  phase (r * (x / Real.sqrt m)) * (scaledCharacteristic m x : ℂ)

private noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(11 / 12 : ℝ) * x^2)

private theorem sqrt_nat_tendsto : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem argument_tendsto (x : ℝ) :
    Tendsto (fun m : ℕ => x / Real.sqrt m) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp sqrt_nat_tendsto).const_mul x

private theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

private theorem integrand_pointwise (r x : ℝ) :
    Tendsto (fun m : ℕ => integrand r m x) atTop (𝓝 (gaussian x : ℂ)) := by
  have ha := (argument_tendsto x).const_mul r
  rw [mul_zero] at ha
  have hphase := (phase_continuous.tendsto 0).comp ha
  have hscaled := (Complex.continuous_ofReal.tendsto (gaussian x)).comp
    (scaledCharacteristic_pointwise x)
  simpa only [integrand, Function.comp_def, phase, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul] using hphase.mul hscaled

private theorem integrand_measurable (r : ℝ) (m : ℕ) : Measurable (integrand r m) := by
  have hscaled : Measurable (scaledCharacteristic m) := by
    unfold scaledCharacteristic
    apply Measurable.indicator _ measurableSet_Icc
    unfold characteristic
    fun_prop
  have hp : Measurable (fun x : ℝ => r * (x / Real.sqrt m)) := by fun_prop
  exact (phase_continuous.measurable.comp hp).mul (Complex.continuous_ofReal.measurable.comp hscaled)

private theorem tendsto_integrand_integral (r : ℝ) :
    Tendsto (fun m => ∫ x, integrand r m x) atTop (𝓝 (∫ x, (gaussian x : ℂ))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ =>
    Real.exp (-(1 / Real.pi^2) * x^2))
  · exact Eventually.of_forall fun m => (integrand_measurable r m).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact Eventually.of_forall fun x => by
      simpa only [integrand, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        one_mul] using scaledCharacteristic_dominated hm x
  · exact integrable_exp_neg_mul_sq (by positivity)
  · exact Eventually.of_forall (integrand_pointwise r)

private theorem integral_integrand (r : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ x, integrand r m x) = (Real.sqrt m : ℂ) *
      (∫ t in -Real.pi..Real.pi, phase (r*t) * ((characteristic t ^ (2*m) : ℝ) : ℂ)) := by
  let z := Real.sqrt (m : ℝ)
  let f (t : ℝ) := phase (r*t) * ((characteristic t ^ (2*m) : ℝ) : ℂ)
  have hz : 0 < z := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hπz : 0 ≤ Real.pi*z := mul_nonneg Real.pi_pos.le hz.le
  have he (x : ℝ) : integrand r m x =
      (Set.Icc (-(Real.pi*z)) (Real.pi*z)).indicator (fun x => f (x/z)) x := by
    by_cases h : x ∈ Set.Icc (-(Real.pi*z)) (Real.pi*z)
    · simp [integrand, scaledCharacteristic, f, ← show z = Real.sqrt m from rfl, h]
    · simp [integrand, scaledCharacteristic, f, ← show z = Real.sqrt m from rfl, h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -(Real.pi*z) ≤ Real.pi*z),
    intervalIntegral.integral_comp_div f hz.ne']
  simp only [neg_div, mul_div_cancel_right₀ _ hz.ne', Complex.real_smul, z, f]

private theorem eventually_degree_nonneg (r : ℤ) : ∀ᶠ m : ℕ in atTop, 0 ≤ 5*(m : ℤ)+r := by
  have hr : -r ≤ (r.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (show -r ≤ ((-r).natAbs : ℤ) from Int.le_natAbs)
  filter_upwards [eventually_ge_atTop (r.natAbs+1)] with m hm
  omega

private theorem shiftedCoefficient_integral (r : ℤ) {m : ℕ} (hm : 0 < m)
    (hd : 0 ≤ 5*(m : ℤ)+r) :
    (Real.sqrt m : ℂ) * ((shiftedCoefficient r m : ℂ) / (30 : ℂ)^(2*m)) =
      (∫ x, integrand (-(r : ℝ)) m x) / (2 * Real.pi : ℂ) := by
  have hc : ((Int.toNat (5*(m : ℤ)+r) : ℕ) : ℤ) = 5*(m : ℤ)+r := Int.toNat_of_nonneg hd
  have hc' : ((Int.toNat (5*(m : ℤ)+r) : ℕ) : ℝ) = 5*(m : ℝ)+(r : ℝ) := by exact_mod_cast hc
  have hshift : ((5*m : ℕ) : ℝ) - ((Int.toNat (5*(m : ℤ)+r) : ℕ) : ℝ) = -(r : ℝ) := by
    rw [hc',Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [shiftedCoefficient, shifted_coefficient_integral, hshift, integral_integrand (-(r : ℝ)) hm]
  unfold phase
  ring

private theorem shiftedCoefficient_scaled_tendsto_raw (r : ℤ) :
    Tendsto (fun m : ℕ => Real.sqrt m * ((shiftedCoefficient r m : ℝ) / 30^(2*m))) atTop
      (𝓝 ((∫ x, gaussian x) / (2 * Real.pi))) := by
  have hInt := (tendsto_integrand_integral (-(r : ℝ))).div_const (2 * Real.pi : ℂ)
  have hscaled : Tendsto (fun m : ℕ =>
      (Real.sqrt m : ℂ) * ((shiftedCoefficient r m : ℂ) / (30 : ℂ)^(2*m))) atTop
      (𝓝 ((∫ x, (gaussian x : ℂ)) / (2 * Real.pi : ℂ))) := by
    apply hInt.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_degree_nonneg r] with m hm hd
    exact (shiftedCoefficient_integral r hm hd).symm
  have ha := (Complex.continuous_re.tendsto _).comp hscaled
  have hcoe (m : ℕ) :
      (Real.sqrt m : ℂ) * ((shiftedCoefficient r m : ℂ) / (30 : ℂ)^(2*m)) =
        ((Real.sqrt m * ((shiftedCoefficient r m : ℝ) / 30^(2*m)) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hlim : (∫ x, (gaussian x : ℂ)) / (2 * Real.pi : ℂ) =
      (((∫ x, gaussian x) / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    push_cast
    rfl
  simpa only [Function.comp_def, hcoe, hlim, Complex.ofReal_re] using ha

/-- Any fixed signed shift has the same normalized Gaussian limit as the centre. -/
theorem shiftedCoefficient_scaled_tendsto (r : ℤ) :
    Tendsto (fun m : ℕ => Real.sqrt m * ((shiftedCoefficient r m : ℝ) / 30^(2*m))) atTop
      (𝓝 (Real.sqrt (3 / (11 * Real.pi)))) := by
  have hz (m : ℕ) : shiftedCoefficient 0 m = coefficient m := by
    have hd : (5*(m : ℤ)).toNat = 5*m := by omega
    simp [shiftedCoefficient, coefficient, hd]
  have h₀ := shiftedCoefficient_scaled_tendsto_raw 0
  simp_rw [hz] at h₀
  have hEq := tendsto_nhds_unique h₀ coefficient_scaled_tendsto
  rw [← hEq]
  exact shiftedCoefficient_scaled_tendsto_raw r

private theorem central_eventually_ne_zero : ∀ᶠ m : ℕ in atTop, (coefficient m : ℝ) ≠ 0 := by
  have hg : 0 < Real.sqrt (3 / (11 * Real.pi)) := by positivity
  filter_upwards [(tendsto_order.mp coefficient_scaled_tendsto).1 0 hg] with m hm
  intro hc
  simp [hc] at hm

private theorem sqrt_index_ratio_tendsto (q : ℕ) :
    Tendsto (fun m : ℕ => Real.sqrt m / Real.sqrt (m-q : ℕ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun m : ℕ => ((m-q : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => (1 : ℝ) - q * (m : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hinv.const_mul (q : ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop q] with m hm
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [Nat.cast_sub hm.le]
    field_simp
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (((m-q : ℕ) : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hsub
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
  rw [div_one] at h
  apply h.congr'
  exact .of_forall fun m => by
    change 1 / Real.sqrt (((m-q : ℕ) : ℝ) / m) = Real.sqrt m / Real.sqrt (m-q : ℕ)
    rw [Real.sqrt_div (by positivity), one_div_div]

/-- Removing two times q ordinary vertices contributes a factor of 30 to the power minus two times q. -/
theorem shiftedCoefficient_ratio_tendsto (r : ℤ) (q : ℕ) :
    Tendsto (fun m : ℕ => (shiftedCoefficient r (m-q) : ℝ) / (coefficient m : ℝ)) atTop
      (𝓝 ((1 : ℝ) / 30^(2*q))) := by
  have hg : 0 < Real.sqrt (3 / (11 * Real.pi)) := by positivity
  have hA := (shiftedCoefficient_scaled_tendsto r).comp (tendsto_sub_atTop_nat q)
  have hN := hA.div coefficient_scaled_tendsto hg.ne'
  rw [div_self hg.ne'] at hN
  have h := (hN.mul (sqrt_index_ratio_tendsto q)).mul_const ((1 : ℝ) / 30^(2*q))
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop q, central_eventually_ne_zero] with m hm hc
  have h₁ : Real.sqrt (m : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))).ne'
  have h₂ : Real.sqrt (m-q : ℕ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (Nat.sub_pos_of_lt hm))).ne'
  have hpow : (30 : ℝ)^(2*m) = (30 : ℝ)^(2*(m-q)) * (30 : ℝ)^(2*q) := by
    rw [← pow_add]
    congr 1
    omega
  change (((Real.sqrt (m-q : ℕ) * ((shiftedCoefficient r (m-q) : ℝ) / 30^(2*(m-q)))) /
      (Real.sqrt m * ((coefficient m : ℝ) / 30^(2*m)))) *
      (Real.sqrt m / Real.sqrt (m-q : ℕ))) * ((1 : ℝ) / 30^(2*q)) = _
  rw [hpow]
  field_simp [h₁,h₂,hc]

/-- Replace s of the ordinary vertex factors by the fixed polynomial Q. -/
noncomputable def markedCoefficient (Q : ℤ[X]) (s : ℕ) (ℓ : ℤ) (m : ℕ) : ℤ :=
  (rainbowVertexPolynomial ^ (2*m-s) * Q).coeff (Int.toNat (5*(m : ℤ)-ℓ))

private theorem coeff_mul_split (A B : ℤ[X]) (d : ℕ) (h : ∀ j ∈ B.support, j ≤ d) :
    (A*B).coeff d = ∑ j ∈ B.support, A.coeff (d-j) * B.coeff j := by
  calc
    _ = (A * B.sum fun j c => monomial j c).coeff d := by rw [sum_monomial_eq]
    _ = _ := by
      rw [Polynomial.sum_def, Finset.mul_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j hj
      conv_lhs => rw [show d = (d-j)+j by exact (Nat.sub_add_cancel (h j hj)).symm]
      exact coeff_mul_monomial A j (d-j) (B.coeff j)

private theorem vertex_eval_one : rainbowVertexPolynomial.eval 1 = 30 := by
  rw [rainbowVertexPolynomial_factorization]
  norm_num

private theorem eval_one_eq_sum_coeff (B : ℤ[X]) :
    (∑ j ∈ B.support, (B.coeff j : ℝ)) = ((B.eval 1 : ℤ) : ℝ) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Int.cast_sum]
  simp

/-- A fixed replacement contributes its value at one divided by the removed factor of 30. -/
theorem markedCoefficient_ratio_tendsto (Q : ℤ[X]) (s : ℕ) (ℓ : ℤ) :
    Tendsto (fun m : ℕ => (markedCoefficient Q s ℓ m : ℝ) / (coefficient m : ℝ)) atTop
      (𝓝 (((Q.eval 1 : ℤ) : ℝ) / 30^s)) := by
  classical
  let q := (s+1)/2
  let b := 2*q-s
  let B := rainbowVertexPolynomial^b * Q
  let r (j : ℕ) : ℤ := 5*(q : ℤ)-ℓ-(j : ℤ)
  have hb : b+s = 2*q := by dsimp [b,q]; omega
  have hsum : Tendsto (fun m : ℕ =>
      ∑ j ∈ B.support, (B.coeff j : ℝ) * ((shiftedCoefficient (r j) (m-q) : ℝ) / (coefficient m : ℝ)))
      atTop (𝓝 (∑ j ∈ B.support, (B.coeff j : ℝ) * ((1 : ℝ) / 30^(2*q)))) :=
    tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (shiftedCoefficient_ratio_tendsto (r j) q))
  have heval : ((B.eval 1 : ℤ) : ℝ) = (30 : ℝ)^b * ((Q.eval 1 : ℤ) : ℝ) := by
    dsimp only [B]
    rw [Polynomial.eval_mul,Polynomial.eval_pow,vertex_eval_one]
    push_cast
    rfl
  have hvalue : (∑ j ∈ B.support, (B.coeff j : ℝ) * ((1 : ℝ) / 30^(2*q))) =
      ((Q.eval 1 : ℤ) : ℝ) / 30^s := by
    rw [← Finset.sum_mul,eval_one_eq_sum_coeff,heval,← hb,pow_add]
    field_simp
  rw [hvalue] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (q+B.natDegree+ℓ.natAbs+1)] with m hm
  let d := Int.toNat (5*(m : ℤ)-ℓ)
  have hℓ : ℓ ≤ (ℓ.natAbs : ℤ) := Int.le_natAbs
  have hd : (d : ℤ) = 5*(m : ℤ)-ℓ := Int.toNat_of_nonneg (by omega)
  have hj (j : ℕ) (hj : j ∈ B.support) : j ≤ d := by
    have hdeg := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hpow : 2*m-s = 2*(m-q)+b := by omega
  symm
  rw [markedCoefficient,hpow,pow_add,mul_assoc]
  change (((rainbowVertexPolynomial^(2*(m-q))*B).coeff d : ℤ) : ℝ) / (coefficient m : ℝ) = _
  rw [coeff_mul_split _ _ _ hj,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj'
  have hshift : d-j = Int.toNat (5*((m-q : ℕ) : ℤ)+r j) := by
    have hjd := hj j hj'
    dsimp [r]
    omega
  rw [hshift,Int.cast_mul]
  change (shiftedCoefficient (r j) (m-q) : ℝ) * (B.coeff j : ℝ) / (coefficient m : ℝ) = _
  ring

open scoped Asymptotics

/-- When Q has nonzero value at one, the marked coefficient has the stated asymptotic equivalent. -/
theorem markedCoefficient_asymptotic (Q : ℤ[X]) (s : ℕ) (ℓ : ℤ) (hQ : Q.eval 1 ≠ 0) :
    (fun m : ℕ => (markedCoefficient Q s ℓ m : ℝ)) ~[atTop]
      (fun m : ℕ => (((Q.eval 1 : ℤ) : ℝ) / 30^s) * (coefficient m : ℝ)) := by
  let c := ((Q.eval 1 : ℤ) : ℝ) / 30^s
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hQ) (by positivity)
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
  · have h := (markedCoefficient_ratio_tendsto Q s ℓ).div_const c
    change Tendsto _ atTop (𝓝 (c/c)) at h
    rw [div_self hc] at h
    change Tendsto (fun m : ℕ => (markedCoefficient Q s ℓ m : ℝ) / (c * (coefficient m : ℝ))) atTop (𝓝 1)
    simpa only [Pi.div_apply, div_div, mul_comm, c] using h
  · exact central_eventually_ne_zero.mono fun m hm => mul_ne_zero hc hm

end OpenProblems.QEDE060.MarkedRainbowCoefficient
