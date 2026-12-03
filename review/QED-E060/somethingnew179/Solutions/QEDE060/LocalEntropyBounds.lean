import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Solutions.QEDE060.LocalPeakTaylor

/-! Quadratic bounds for centered finite Gibbs laws near the uniform reference. -/

open scoped BigOperators
open Set

namespace QEDE060.LocalEntropyBounds

open LocalPeakGeometry

private theorem segment_abs_bounds {u η t : ℝ} (hu : |u| ≤ η) (ht : t ∈ Icc (0 : ℝ) 1) :
    -η ≤ u * t ∧ u * t ≤ η := by
  have hη := (abs_nonneg u).trans hu
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 ht.1
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hu).2 ht.1
  have h₃ := mul_le_mul_of_nonneg_left ht.2 hη
  exact ⟨by linarith, by linarith⟩

private theorem deriv_scaled_id (u t : ℝ) : HasDerivAt (fun x : ℝ => u * x) u t := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul u

/-- The exponential is bounded by the quadratic Taylor expression on the
symmetric interval of radius `η`. -/
theorem exp_quadratic_upper {u η : ℝ} (hu : |u| ≤ η) :
    Real.exp u ≤ 1 + u + Real.exp η * u ^ 2 / 2 := by
  let g := fun t => Real.exp (u * t) - u * t
  let g' := fun t => u * Real.exp (u * t) - u
  let g'' := fun t => u ^ 2 * Real.exp (u * t)
  have he (t : ℝ) : HasDerivAt (fun x => Real.exp (u * x)) (u * Real.exp (u * t)) t := by
    simpa only [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (u * t)).comp t (deriv_scaled_id u t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := (he t).fun_sub (deriv_scaled_id u t)
  have hgg (t : ℝ) : HasDerivAt g' (g'' t) t := by
    have h := ((he t).const_mul u).sub_const u
    change HasDerivAt g' (u * (u * Real.exp (u * t))) t at h
    rwa [← mul_assoc, ← pow_two] at h
  have h := taylor_upper g g' g'' (-(Real.exp η * u ^ 2))
    (fun t _ => hg t) (fun t _ => hgg t) (by simp [g']) (fun t ht => by
      have hb := (segment_abs_bounds hu ⟨ht.1.le, ht.2.le⟩).2
      simpa only [g'', neg_neg, mul_comm (u ^ 2)] using
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sq_nonneg u))
  simp only [g, mul_one, mul_zero, Real.exp_zero, sub_zero, neg_div, sub_neg_eq_add] at h
  linarith

/-- Quadratic bounds for the relative entropy of a mean-one perturbation. -/
theorem log_perturb_quadratic_bounds {u η : ℝ} (hu : |u| ≤ η) (hη : η < 1) :
    u + u ^ 2 / (2 * (1 + η)) ≤ (1 + u) * Real.log (1 + u) ∧
      (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 / (2 * (1 - η)) := by
  let z := fun t : ℝ => 1 + u * t
  let g := fun t => z t * Real.log (z t) - u * t
  let g' := fun t => u * Real.log (z t)
  let g'' := fun t => u ^ 2 / z t
  have hz (t : ℝ) : HasDerivAt z u t := (deriv_scaled_id u t).const_add 1
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < z t := by
    change 0 < 1 + u * t
    linarith [(segment_abs_bounds hu ht).1]
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => Real.log (z x)) ((z t)⁻¹ * u) t :=
    (Real.hasDerivAt_log (hpos t ht).ne').comp t (hz t)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hd := ((hz t).fun_mul (hl t ht)).fun_sub (deriv_scaled_id u t)
    change HasDerivAt g (u * Real.log (z t) + z t * ((z t)⁻¹ * u) - u) t at hd
    rwa [← mul_assoc (z t), mul_inv_cancel₀ (hpos t ht).ne', one_mul, add_sub_cancel_right] at hd
  have hgg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g' (g'' t) t := by
    have hd := (hl t ht).const_mul u
    change HasDerivAt g' (u * ((z t)⁻¹ * u)) t at hd
    rwa [show u * ((z t)⁻¹ * u) = g'' t by simp only [g'', div_eq_mul_inv]; ring] at hd
  have hstat : g' 0 = 0 := by simp [g', z]
  have h := taylor_upper g g' g'' (-(u ^ 2 / (1 - η))) hg hgg hstat (fun t ht => by
    have hzle : 1 - η ≤ z t := by
      change 1 - η ≤ 1 + u * t
      linarith [(segment_abs_bounds hu ⟨ht.1.le, ht.2.le⟩).1]
    simpa only [g'', neg_neg] using
      div_le_div_of_nonneg_left (sq_nonneg u) (sub_pos.mpr hη) hzle)
  have hlower := taylor_upper (fun t => -g t) (fun t => -g' t) (fun t => -g'' t)
    (u ^ 2 / (1 + η)) (fun t ht => (hg t ht).neg) (fun t ht => (hgg t ht).neg)
    (by rw [hstat, neg_zero]) (fun t ht => by
      have hzle : z t ≤ 1 + η := by
        change 1 + u * t ≤ 1 + η
        linarith [(segment_abs_bounds hu ⟨ht.1.le, ht.2.le⟩).2]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg u)
        (hpos t ⟨ht.1.le, ht.2.le⟩) hzle))
  simp only [g, z, mul_one, mul_zero, add_zero, Real.log_one, sub_zero,
    neg_div, sub_neg_eq_add] at h
  simp only [g, z, mul_one, mul_zero, add_zero, Real.log_one, sub_zero, neg_zero] at hlower
  rw [div_div, mul_comm (1 - η)] at h
  rw [div_div, mul_comm (1 + η)] at hlower
  exact ⟨by linarith, by linarith⟩

/-- A quadratic upper bound for the relative entropy of a mean-one perturbation. -/
theorem log_perturb_quadratic_upper {u η : ℝ} (hu : |u| ≤ η) (hη : η < 1) :
    (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 / (2 * (1 - η)) :=
  (log_perturb_quadratic_bounds hu hη).2

/-- Quadratic control of `x log x` with its linear term removed. -/
theorem xlogx_quadratic_bounds {a d ρ : ℝ} (hd : |d| ≤ ρ) (hr : ρ < a) :
    d ^ 2 / (2 * (a + ρ)) ≤
      (a + d) * Real.log (a + d) - a * Real.log a - (1 + Real.log a) * d ∧
    (a + d) * Real.log (a + d) - a * Real.log a - (1 + Real.log a) * d ≤
      d ^ 2 / (2 * (a - ρ)) := by
  have hr₀ := (abs_nonneg d).trans hd
  have ha := hr₀.trans_lt hr
  have hh : |d / a| ≤ ρ / a := by
    rw [abs_div, abs_of_nonneg ha.le]
    exact div_le_div_of_nonneg_right hd ha.le
  have h := log_perturb_quadratic_bounds hh ((div_lt_one ha).mpr hr)
  have hunit : 0 < 1 + d / a := by
    have hpos : 0 < a + d := by linarith [(abs_le.mp hd).1]
    have he : 1 + d / a = (a + d) / a := by field_simp [ha.ne']
    rw [he]
    exact div_pos hpos ha
  have hlog : Real.log (a + d) = Real.log a + Real.log (1 + d / a) := by
    rw [← Real.log_mul ha.ne' hunit.ne']
    congr 1
    field_simp [ha.ne']
  rw [hlog]
  have hmid : (a + d) * (Real.log a + Real.log (1 + d / a)) - a * Real.log a -
      (1 + Real.log a) * d = a * ((1 + d / a) * Real.log (1 + d / a) - d / a) := by
    field_simp [ha.ne']; ring
  rw [hmid]
  have hplus : a * ((d / a) ^ 2 / (2 * (1 + ρ / a))) = d ^ 2 / (2 * (a + ρ)) := by
    field_simp [ha.ne', (add_pos_of_pos_of_nonneg ha hr₀).ne']
  have hminus : a * ((d / a) ^ 2 / (2 * (1 - ρ / a))) = d ^ 2 / (2 * (a - ρ)) := by
    field_simp [ha.ne', (sub_pos.mpr hr).ne']
  constructor
  · rw [← hplus]
    exact mul_le_mul_of_nonneg_left (by linarith [h.1]) ha.le
  · rw [← hminus]
    exact mul_le_mul_of_nonneg_left (by linarith [h.2]) ha.le

/-- The exponential estimate can use a rational coefficient for rational `η`. -/
theorem exp_le_reciprocal {η : ℝ} (hη : η < 1) : Real.exp η ≤ (1 - η)⁻¹ := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hlog := Real.log_le_sub_one_of_pos hpos
  calc
    Real.exp η ≤ Real.exp (-Real.log (1 - η)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log hpos]

section Finite

variable {S : Type} [Fintype S]

/-- The log moment generating function of a centered bounded variable. -/
theorem log_weighted_exp_le (p u : S → ℝ) (η : ℝ)
    (hp : ∀ s, 0 ≤ p s) (htotal : ∑ s, p s = 1)
    (hmean : ∑ s, p s * u s = 0) (hbound : ∀ s, |u s| ≤ η) :
    Real.log (∑ s, p s * Real.exp (u s)) ≤
      Real.exp η / 2 * ∑ s, p s * u s ^ 2 := by
  have hpos : 0 < ∑ s, p s * Real.exp (u s) := by
    have hle : ∑ s, p s * Real.exp (-η) ≤ ∑ s, p s * Real.exp (u s) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (abs_le.mp (hbound s)).1) (hp s)
    rw [← Finset.sum_mul, htotal, one_mul] at hle
    exact (Real.exp_pos _).trans_le hle
  have hpoint (s : S) : p s * Real.exp (u s) ≤
      p s + p s * u s + Real.exp η / 2 * (p s * u s ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (exp_quadratic_upper (hbound s)) (hp s)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpoint s)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htotal, hmean, add_zero] at hs
  exact (Real.log_le_sub_one_of_pos hpos).trans (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hs))

/-- A mean-preserving positive reference tilt incurs at most this quadratic
relative entropy cost. -/
theorem weighted_log_perturb_le (p u : S → ℝ) (η : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hmean : ∑ s, p s * u s = 0)
    (hbound : ∀ s, |u s| ≤ η) (hη : η < 1) :
    (∑ s, p s * ((1 + u s) * Real.log (1 + u s))) ≤
      (∑ s, p s * u s ^ 2) / (2 * (1 - η)) := by
  have hpoint (s : S) : p s * ((1 + u s) * Real.log (1 + u s)) ≤
      p s * u s + (p s * u s ^ 2) / (2 * (1 - η)) := by
    simpa only [mul_add, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (log_perturb_quadratic_upper (hbound s) hη) (hp s)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpoint s)
  simpa only [Finset.sum_add_distrib, hmean, zero_add, div_eq_mul_inv, ← Finset.sum_mul] using hs

end Finite

end QEDE060.LocalEntropyBounds
