import Solutions.QEDE060.LocalGibbsReference
import Solutions.QEDE060.LocalOverlapGeometry
import Solutions.QEDE060.LocalPeakQuantitative

/-!
# Summed entropy bounds for the uniform neighbourhood
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalSpectrumLaw QEDE060.LocalEntropyBounds QEDE060.LocalPeakQuantitative

namespace QEDE060

private theorem centered_sum_xlogx_bounds {ι : Type*} [Fintype ι] (x : ι → ℝ) (a ρ : ℝ)
    (hz : ∑ i, x i = 0) (hclose : ∀ i, |x i| ≤ ρ) (hr : ρ < a) :
    (∑ i, x i ^ 2) / (2 * (a + ρ)) ≤
      (∑ i, ((a + x i) * Real.log (a + x i) - a * Real.log a)) ∧
    (∑ i, ((a + x i) * Real.log (a + x i) - a * Real.log a)) ≤
      (∑ i, x i ^ 2) / (2 * (a - ρ)) := by
  have h (i : ι) := xlogx_quadratic_bounds (hclose i) hr
  have hlo := sum_le_sum (s := univ) (fun i _ => (h i).1)
  have hhi := sum_le_sum (s := univ) (fun i _ => (h i).2)
  simp only [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, div_eq_mul_inv, ← sum_mul] at hlo hhi ⊢
  exact ⟨hlo, hhi⟩

theorem rowEntropy_bounds (δ : RowVector) (hs : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    (5 / 2 : ℝ) * Real.log (5 / 4) + rowNormSq δ / (4 * (5 / 4 + 1 / 2500)) ≤
      (1 / 2 : ℝ) * ∑ i, ((5 / 4 + δ i) * Real.log (5 / 4 + δ i)) ∧
    (1 / 2 : ℝ) * (∑ i, ((5 / 4 + δ i) * Real.log (5 / 4 + δ i))) ≤
      (5 / 2 : ℝ) * Real.log (5 / 4) + rowNormSq δ / (4 * (5 / 4 - 1 / 2500)) := by
  have h := centered_sum_xlogx_bounds δ (5 / 4) (1 / 2500) hs hδ (by norm_num)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold rowNormSq
  obtain ⟨hl, hu⟩ := h
  constructor <;> (ring_nf at hl hu ⊢; linarith only [hl, hu])

theorem overlapEntropy_bounds (n : Fin 9 → ℝ) (hs : ∑ v, (n v - (1 / 9 : ℝ)) = 0)
    (hn : ∀ v, |n v - (1 / 9 : ℝ)| ≤ 1 / 10000000) :
    -(3 / 2 : ℝ) * Real.log 9 + (3 / 4 : ℝ) * (8999 / 1000) * (∑ v, (n v - 1 / 9) ^ 2) ≤
      (3 / 2 : ℝ) * (∑ v, n v * Real.log (n v)) ∧
    (3 / 2 : ℝ) * (∑ v, n v * Real.log (n v)) ≤
      -(3 / 2 : ℝ) * Real.log 9 + (3 / 4 : ℝ) * (9001 / 1000) * (∑ v, (n v - 1 / 9) ^ 2) := by
  have h := centered_sum_xlogx_bounds (fun v => n v - 1 / 9) (1 / 9) (1 / 10000000)
    hs hn (by norm_num)
  have hn_eq (v : Fin 9) : (1 / 9 : ℝ) + (n v - 1 / 9) = n v := by ring
  simp only [hn_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, Real.log_div one_ne_zero (show (9 : ℝ) ≠ 0 by norm_num), Real.log_one, zero_sub] at h
  have hsquares : 0 ≤ ∑ v, (n v - 1 / 9) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hl, hu⟩ := h
  constructor <;> (ring_nf at hl hu hsquares ⊢; linarith only [hl, hu, hsquares])

private theorem rowNormSq_div (z : RowVector) (n : ℝ) :
    rowNormSq (fun j => z j / n) = rowNormSq z / n ^ 2 := by
  simp only [rowNormSq, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]

private theorem inverseQuadratic_div (z : RowVector) (n : ℝ) :
    inverseQuadratic (fun j => z j / n) = inverseQuadratic z / n ^ 2 := by
  have hp (i : Fin 4) : parameter (fun j => z j / n) i = parameter z i / n := by
    simp only [parameter, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  unfold inverseQuadratic
  simp_rw [hp]
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem rowNormSq_div_mul (z : RowVector) {n : ℝ} (hn : n ≠ 0) :
    n * rowNormSq (fun j => z j / n) = rowNormSq z * n⁻¹ := by
  rw [rowNormSq_div]
  field_simp [hn]

theorem inverseQuadratic_div_mul (z : RowVector) {n : ℝ} (hn : n ≠ 0) :
    n * inverseQuadratic (fun j => z j / n) = inverseQuadratic z * n⁻¹ := by
  rw [inverseQuadratic_div]
  field_simp [hn]

theorem row_correction_normalize {n : Overlap} {m : LocalPeakGeometry.EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (p : ColourPair) (c k : ℝ) :
    let δ := edgeMeanDeviation n m p
    let z := rowDeviation (m - LocalPeakGeometry.uniformEdges) (encodeColourPair p)
    n p * (c * inverseQuadratic δ + rowNormSq δ / k) =
      (c * inverseQuadratic z + rowNormSq z / k) * (n p)⁻¹ := by
  let z := rowDeviation (m - LocalPeakGeometry.uniformEdges) (encodeColourPair p)
  change n p * (c * inverseQuadratic (edgeMeanDeviation n m p) + rowNormSq (edgeMeanDeviation n m p) / k) = _
  rw [funext (edgeMeanDeviation_eq_rowDeviation hn hdegree p)]
  calc
    _ = c * (n p * inverseQuadratic (fun i => z i / n p)) +
        (n p * rowNormSq (fun i => z i / n p)) / k := by ring
    _ = _ := by rw [inverseQuadratic_div_mul z (hn p).ne', rowNormSq_div_mul z (hn p).ne']; ring

theorem sum_local_rows_decomposition {n : Overlap} (hn : IsOverlap n) (r : Overlap) :
    (∑ p, (n p * r p + (3 / 2 : ℝ) * (n p * Real.log (n p)))) =
      uniformLogValue + (∑ v, n (decodeColourPair v) *
        (r (decodeColourPair v) - logFactor uniformSpectrumProbability)) +
        ((3 / 2 : ℝ) * (∑ v, n (decodeColourPair v) * Real.log (n (decodeColourPair v))) +
          (3 / 2 : ℝ) * Real.log 9) := by
  have he (f : ColourPair → ℝ) : (∑ p, f p) = (∑ v, f (decodeColourPair v)) :=
    (colourPairEquiv.symm.sum_comp f).symm
  calc
    _ = (∑ p, n p * r p) + (3 / 2 : ℝ) * (∑ p, n p * Real.log (n p)) := by
      simp only [sum_add_distrib, mul_sum]
    _ = uniformLogValue + (∑ p, n p * (r p - logFactor uniformSpectrumProbability)) +
        ((3 / 2 : ℝ) * (∑ p, n p * Real.log (n p)) + (3 / 2 : ℝ) * Real.log 9) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, overlap_sum hn, one_mul, logFactor_uniform_eq,
        uniformLogValue, Real.log_div (show (5 : ℝ) ≠ 0 by norm_num) (show (4 : ℝ) ≠ 0 by norm_num)]
      ring
    _ = _ := by
      rw [he (fun p => n p * (r p - logFactor uniformSpectrumProbability)),
        he (fun p => n p * Real.log (n p))]

end QEDE060
