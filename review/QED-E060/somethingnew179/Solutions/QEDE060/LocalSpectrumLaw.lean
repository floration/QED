import Solutions.QEDE060.LocalEntropyBounds

/-! The feasible uniform-reference tilt for the actual 36 local spectra. -/

open scoped BigOperators

namespace QEDE060.LocalSpectrumLaw

open UniformHessian LocalEntropyBounds

abbrev SpectrumIndex := Fin SpectrumData.spectra.length
abbrev RowVector := Fin 4 → ℝ

private def spectrum (s : SpectrumIndex) : SpectrumData.Spectrum := SpectrumData.spectra.get s

private def uniformRat (s : SpectrumIndex) : ℚ := (SpectrumData.weight (spectrum s) : ℚ) / 900

private def centeredRat (s : SpectrumIndex) (i : Fin 4) : ℚ :=
  (SpectrumData.coord i (spectrum s) : ℚ) - 5 / 4

/-- The probability of a spectrum under the uniform reference. -/
noncomputable def uniformLaw (s : SpectrumIndex) : ℝ := uniformRat s

/-- The centered spectrum coordinates. -/
noncomputable def centeredSpectrum (s : SpectrumIndex) (i : Fin 4) : ℝ := centeredRat s i

private theorem uniformRat_pos : ∀ s, 0 < uniformRat s := by decide +kernel
private theorem uniformRat_sum : ∑ s, uniformRat s = 1 := by decide +kernel

private theorem uniformRat_centered : ∀ i, ∑ s, uniformRat s * centeredRat s i = 0 := by
  decide +kernel

private theorem covariance_pair_rat : ∀ i j,
    ∑ s, uniformRat s * centeredRat s i * centeredRat s j = uniformCovariance i j := by
  decide +kernel

private theorem spectrum_coord_sum : ∀ s, ∑ j, SpectrumData.coord j (spectrum s) = 5 := by
  decide +kernel

theorem uniformLaw_pos (s : SpectrumIndex) : 0 < uniformLaw s := by
  unfold uniformLaw
  exact_mod_cast uniformRat_pos s

theorem uniformLaw_sum : ∑ s, uniformLaw s = 1 := by
  unfold uniformLaw
  exact_mod_cast uniformRat_sum

theorem uniformLaw_centered (i : Fin 4) : ∑ s, uniformLaw s * centeredSpectrum s i = 0 := by
  unfold uniformLaw centeredSpectrum
  exact_mod_cast uniformRat_centered i

theorem covariance_pair (i j : Fin 4) :
    ∑ s, uniformLaw s * centeredSpectrum s i * centeredSpectrum s j = (uniformCovariance i j : ℝ) := by
  unfold uniformLaw centeredSpectrum
  exact_mod_cast covariance_pair_rat i j

/-- Apply the inverse covariance to a row-mean change. -/
noncomputable def parameter (δ : RowVector) (i : Fin 4) : ℝ :=
  ∑ j, (inverseCovariance i j : ℝ) * δ j

/-- The quadratic of the inverse covariance. -/
noncomputable def inverseQuadratic (δ : RowVector) : ℝ := ∑ i, δ i * parameter δ i

/-- A centered spectrum's linear score under the inverse-covariance parameter. -/
noncomputable def score (δ : RowVector) (s : SpectrumIndex) : ℝ :=
  ∑ i, centeredSpectrum s i * parameter δ i

/-- A finite feasible law obtained by an affine tilt of the uniform law. -/
noncomputable def affineLaw (δ : RowVector) (s : SpectrumIndex) : ℝ :=
  uniformLaw s * (1 + score δ s)

theorem score_mean (δ : RowVector) : ∑ s, uniformLaw s * score δ s = 0 := by
  simp only [score, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, uniformLaw_centered, zero_mul, Finset.sum_const_zero]

theorem affineLaw_sum (δ : RowVector) : ∑ s, affineLaw δ s = 1 := by
  simp only [affineLaw, mul_add, mul_one, Finset.sum_add_distrib, uniformLaw_sum, score_mean, add_zero]

private theorem parameter_covariance (δ : RowVector) (hz : ∑ i, δ i = 0) (i : Fin 4) :
    ∑ j, (uniformCovariance i j : ℝ) * parameter δ j = δ i := by
  have hentry (k : Fin 4) : ∑ j, (uniformCovariance i j : ℝ) * (inverseCovariance j k : ℝ) =
      (if i = k then (1 : ℝ) else 0) - 1 / 4 := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, apply_ite] using
        congrArg (fun q : ℚ => (q : ℝ)) (covariance_inverse i k)
  simp only [parameter, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hentry, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hz,
    mul_zero, sub_zero]

/-- The affine law has the prescribed centered means. -/
theorem affineLaw_mean (δ : RowVector) (hz : ∑ i, δ i = 0) (i : Fin 4) :
    ∑ s, affineLaw δ s * centeredSpectrum s i = δ i := by
  calc
    _ = ∑ s, uniformLaw s * centeredSpectrum s i +
          ∑ s, uniformLaw s * centeredSpectrum s i * score δ s := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      unfold affineLaw
      ring
    _ = _ := by
      rw [uniformLaw_centered, zero_add]
      simp only [score, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, covariance_pair, parameter_covariance δ hz]

/-- The score variance equals the inverse-covariance quadratic. -/
theorem score_variance (δ : RowVector) (hz : ∑ i, δ i = 0) :
    ∑ s, uniformLaw s * score δ s ^ 2 = inverseQuadratic δ := by
  unfold score
  rw [weighted_square_expansion]
  simp only [covariance_pair, inverseQuadratic]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_right_comm _ (parameter δ i), ← Finset.sum_mul]
  rw [parameter_covariance δ hz]

private theorem inverseCovariance_abs_sum : ∀ i,
    ∑ j, |inverseCovariance i j| ≤ (2 : ℚ) := by decide +kernel

private theorem inverseCovariance_column_sum : ∀ j, ∑ i, inverseCovariance i j = 0 := by
  decide +kernel

private theorem parameter_sum (δ : RowVector) : ∑ i, parameter δ i = 0 := by
  have h (j : Fin 4) : ∑ i, (inverseCovariance i j : ℝ) = 0 := by
    exact_mod_cast inverseCovariance_column_sum j
  simp only [parameter]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]

private theorem parameter_abs_bound (δ : RowVector)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) (i : Fin 4) : |parameter δ i| ≤ 1 / 1250 := by
  have hinv : ∑ j, |(inverseCovariance i j : ℝ)| ≤ 2 := by
    exact_mod_cast inverseCovariance_abs_sum i
  calc
    _ ≤ ∑ j, |(inverseCovariance i j : ℝ) * δ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(inverseCovariance i j : ℝ)| * (1 / 2500 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hδ j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith

/-- A small row-mean change keeps every affine score below the working radius. -/
theorem score_abs_bound (δ : RowVector) (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) (s : SpectrumIndex) :
    |score δ s| ≤ (1 / 200 : ℝ) := by
  have hcoord (i : Fin 4) : centeredSpectrum s i = (SpectrumData.coord i (spectrum s) : ℝ) - 5 / 4 := by
    simp only [centeredSpectrum, centeredRat, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  have heq : score δ s = ∑ i, (SpectrumData.coord i (spectrum s) : ℝ) * parameter δ i := by
    simp only [score, hcoord, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      parameter_sum δ, mul_zero, sub_zero]
  have hsum : ∑ i, (SpectrumData.coord i (spectrum s) : ℝ) = 5 := by
    exact_mod_cast spectrum_coord_sum s
  rw [heq]
  calc
    _ ≤ ∑ i, |(SpectrumData.coord i (spectrum s) : ℝ) * parameter δ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (SpectrumData.coord i (spectrum s) : ℝ) * (1 / 1250 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (parameter_abs_bound δ hδ i) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul, hsum]; norm_num

theorem affineLaw_pos (δ : RowVector) (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) (s : SpectrumIndex) :
    0 < affineLaw δ s := by
  apply mul_pos (uniformLaw_pos s)
  linarith [(abs_le.mp (score_abs_bound δ hδ s)).1]

/-- The fixed-reference Gibbs value loses at least `99/199` times the
inverse-covariance quadratic after subtracting the linear term. -/
theorem gibbs_loss (δ : RowVector) (hz : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    Real.log (∑ s, uniformLaw s * Real.exp (score δ s)) - inverseQuadratic δ ≤
      -(99 / 199 : ℝ) * inverseQuadratic δ := by
  have hv : 0 ≤ inverseQuadratic δ := by
    rw [← score_variance δ hz]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (uniformLaw_pos s).le (sq_nonneg _)
  have hb := log_weighted_exp_le uniformLaw (score δ) (1 / 200)
    (fun s => (uniformLaw_pos s).le) uniformLaw_sum (score_mean δ) (score_abs_bound δ hδ)
  rw [score_variance δ hz] at hb
  have he := exp_le_reciprocal (by norm_num : (1 / 200 : ℝ) < 1)
  have hc : Real.exp (1 / 200) / 2 ≤ (100 / 199 : ℝ) := by norm_num at he ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_right hc hv]

/-- The feasible affine law loses at most `100/199` times the
inverse-covariance quadratic in relative entropy. -/
theorem affineLaw_entropy_cost (δ : RowVector) (hz : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    (∑ s, affineLaw δ s * Real.log (affineLaw δ s / uniformLaw s)) ≤
      (100 / 199 : ℝ) * inverseQuadratic δ := by
  have heq (s : SpectrumIndex) : affineLaw δ s / uniformLaw s = 1 + score δ s := by
    unfold affineLaw
    field_simp [(uniformLaw_pos s).ne']
  have hc := weighted_log_perturb_le uniformLaw (score δ) (1 / 200)
    (fun s => (uniformLaw_pos s).le) (score_mean δ) (score_abs_bound δ hδ) (by norm_num)
  rw [score_variance δ hz] at hc
  calc
    _ = ∑ s, uniformLaw s * ((1 + score δ s) * Real.log (1 + score δ s)) := by
      simp only [heq]
      simp only [affineLaw, mul_assoc]
    _ ≤ inverseQuadratic δ / (2 * (1 - 1 / 200)) := hc
    _ = _ := by ring

end QEDE060.LocalSpectrumLaw
