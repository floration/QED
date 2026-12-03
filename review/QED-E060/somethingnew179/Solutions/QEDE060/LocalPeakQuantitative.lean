import Solutions.QEDE060.LocalSpectrumLaw

/-! Rational comparisons of the local Gibbs bounds with the uniform quadratic. -/

open scoped BigOperators

namespace QEDE060.LocalPeakQuantitative

open UniformHessian LocalSpectrumLaw

/-- Squared norm of a centered row. -/
noncomputable def rowNormSq (z : RowVector) : ℝ := ∑ j, z j ^ 2

/-- The upper Gibbs correction after subtracting the constant and linear terms. -/
noncomputable def upperCorrection (u : Fin 18 → ℝ) (n : Fin 9 → ℝ) : ℝ :=
  (∑ v, (-(99 / 199 : ℝ) * inverseQuadratic (rowDeviation u v) +
    rowNormSq (rowDeviation u v) / (4 * (5 / 4 - 1 / 2500))) * (n v)⁻¹) +
  (3 / 4 : ℝ) * (9001 / 1000) * ∑ v, degreeChange u v ^ 2

/-- The lower affine-law correction after subtracting the constant and linear terms. -/
noncomputable def lowerCorrection (u : Fin 18 → ℝ) (n : Fin 9 → ℝ) : ℝ :=
  (∑ v, (-(100 / 199 : ℝ) * inverseQuadratic (rowDeviation u v) +
    rowNormSq (rowDeviation u v) / (4 * (5 / 4 + 1 / 2500))) * (n v)⁻¹) +
  (3 / 4 : ℝ) * (8999 / 1000) * ∑ v, degreeChange u v ^ 2

/-- The row curvature removes precisely two fifths of the squared row norm. -/
theorem rowEnergy_eq (z : RowVector) :
    rowEnergy z = inverseQuadratic z - (2 / 5 : ℝ) * rowNormSq z := by
  simp only [rowEnergy, rowNormSq, inverseQuadratic, parameter, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem inverseQuadratic_bounds (z : RowVector) (hz : ∑ j, z j = 0) :
    0 ≤ inverseQuadratic z ∧ inverseQuadratic z ≤ (12 / 11 : ℝ) * rowNormSq z := by
  have hre := rowEnergy_le z hz
  rw [rowEnergy_eq] at hre
  change inverseQuadratic z - (2 / 5 : ℝ) * rowNormSq z ≤ (38 / 55 : ℝ) * rowNormSq z at hre
  constructor
  · rw [← score_variance z hz]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (uniformLaw_pos s).le (sq_nonneg _)
  · linarith

private theorem compare_row (q z r : ℝ) (hq : 0 ≤ q) (hqle : q ≤ (12 / 11 : ℝ) * z)
    (hz : 0 ≤ z) (hr : |r - 9| ≤ (1 / 1000 : ℝ)) :
    -(9 / 2 : ℝ) * q + (9 / 5 : ℝ) * z - (13 / 500 : ℝ) * z ≤
      (-(100 / 199 : ℝ) * q + z / (4 * (5 / 4 + 1 / 2500))) * r ∧
    (-(99 / 199 : ℝ) * q + z / (4 * (5 / 4 - 1 / 2500))) * r ≤
      -(9 / 2 : ℝ) * q + (9 / 5 : ℝ) * z + (13 / 500 : ℝ) * z := by
  have hlo : (8999 / 1000 : ℝ) ≤ r := by linarith [(abs_le.mp hr).1]
  have hhi : r ≤ (9001 / 1000 : ℝ) := by linarith [(abs_le.mp hr).2]
  have hcz₁ : 0 ≤ z / (4 * (5 / 4 + 1 / 2500)) := div_nonneg hz (by norm_num)
  have hcz₂ : 0 ≤ z / (4 * (5 / 4 - 1 / 2500)) := div_nonneg hz (by norm_num)
  have hq₁ : -(100 / 199 : ℝ) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) hq
  have hq₂ : -(99 / 199 : ℝ) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) hq
  constructor
  · have h₁ := mul_le_mul_of_nonpos_left hhi hq₁
    have h₂ := mul_le_mul_of_nonneg_left hlo hcz₁
    rw [add_mul]
    refine le_trans ?_ (add_le_add h₁ h₂)
    norm_num
    linarith only [hqle, hz]
  · have h₁ := mul_le_mul_of_nonpos_left hlo hq₂
    have h₂ := mul_le_mul_of_nonneg_left hhi hcz₂
    rw [add_mul]
    refine (add_le_add h₁ h₂).trans ?_
    norm_num
    linarith only [hqle, hz]

private theorem idealCorrection_eq (u : Fin 18 → ℝ) :
    (∑ v, (-(9 / 2 : ℝ) * inverseQuadratic (rowDeviation u v) +
      (9 / 5 : ℝ) * rowNormSq (rowDeviation u v))) +
      (27 / 4 : ℝ) * (∑ v, degreeChange u v ^ 2) = -(1 / 2 : ℝ) * negativeHessian u := by
  rw [negativeHessian_rows]
  simp only [rowEnergy_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem correction_sandwich (u : Fin 18 → ℝ) (n : Fin 9 → ℝ)
    (hrecip : ∀ v, |(n v)⁻¹ - 9| ≤ (1 / 1000 : ℝ)) :
    -(1 / 2 : ℝ) * negativeHessian u - (13 / 250 : ℝ) * (∑ e, u e ^ 2) -
      (3 / 4000 : ℝ) * ((8 / 25 : ℝ) * ∑ e, u e ^ 2) ≤ lowerCorrection u n ∧
    upperCorrection u n ≤ -(1 / 2 : ℝ) * negativeHessian u + (13 / 250 : ℝ) * (∑ e, u e ^ 2) +
      (3 / 4000 : ℝ) * ((8 / 25 : ℝ) * ∑ e, u e ^ 2) := by
  have hrow (v : Fin 9) := inverseQuadratic_bounds (rowDeviation u v) (rowDeviation_sum u v)
  have hz (v : Fin 9) : 0 ≤ rowNormSq (rowDeviation u v) :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcompare (v : Fin 9) := compare_row _ _ _ (hrow v).1 (hrow v).2 (hz v) (hrecip v)
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (hcompare v).1)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (hcompare v).2)
  have hZ : (∑ v, rowNormSq (rowDeviation u v)) ≤ 2 * ∑ e, u e ^ 2 := rowDeviation_norm_bound u
  have hD := degreeChange_norm_bound u
  have hid := idealCorrection_eq u
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hlo hhi
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hid
  unfold lowerCorrection upperCorrection
  constructor <;> linarith only [hlo, hhi, hZ, hD, hid]

/-- The local upper correction loses at least one eighth of the squared edge norm. -/
theorem upper_bound (u : Fin 18 → ℝ) (n : Fin 9 → ℝ)
    (hrecip : ∀ v, |(n v)⁻¹ - 9| ≤ (1 / 1000 : ℝ))
    (htangent : ∀ a, ∑ e, (tangentEntry a e : ℝ) * u e = 0) :
    upperCorrection u n ≤ -(1 / 8 : ℝ) * ∑ e, u e ^ 2 := by
  have hnorm : 0 ≤ ∑ e, u e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  linarith [(correction_sandwich u n hrecip).2, negativeHessian_ge u htangent]

/-- The local lower correction loses at most seven times the squared edge norm. -/
theorem lower_bound (u : Fin 18 → ℝ) (n : Fin 9 → ℝ)
    (hrecip : ∀ v, |(n v)⁻¹ - 9| ≤ (1 / 1000 : ℝ)) :
    -(7 : ℝ) * (∑ e, u e ^ 2) ≤ lowerCorrection u n := by
  have hnorm : 0 ≤ ∑ e, u e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  linarith [(correction_sandwich u n hrecip).1, negativeHessian_le u]

end QEDE060.LocalPeakQuantitative
