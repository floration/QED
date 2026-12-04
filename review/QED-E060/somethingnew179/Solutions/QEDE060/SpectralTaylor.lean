import Solutions.QEDE060.SpectralHessian

/-!
# Uniform quadratic expansion of the spectral objective
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalPeakGeometry QEDE060.LocalEntropyBounds

namespace QEDE060

private noncomputable def xlogxRemainder (a z : ℝ) : ℝ :=
  (a + z) * Real.log (a + z) - a * Real.log a - (1 + Real.log a) * z - (1 / 2 : ℝ) * (z ^ 2 / a)

private theorem xlogxRemainder_abs_le {a z ε : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hz : |z| ≤ ε * a) : |xlogxRemainder a z| ≤ ε * (z ^ 2 / a) := by
  have hr : ε * a < a := by nlinarith only [mul_le_mul_of_nonneg_right hε₁ ha.le, ha]
  have hb := xlogx_quadratic_bounds hz hr
  have hplus : 0 < 1 + ε := by linarith
  have hminus : 0 < 1 - ε := by linarith
  have hlo : (1 / 2 : ℝ) - ε ≤ (1 / 2 : ℝ) / (1 + ε) :=
    (le_div_iff₀ hplus).2 (by nlinarith only [hε₀, sq_nonneg ε])
  have hhi : (1 / 2 : ℝ) / (1 - ε) ≤ (1 / 2 : ℝ) + ε :=
    (div_le_iff₀ hminus).2 (by nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr hε₁)])
  have hrewrite₁ : z ^ 2 / (2 * (a + ε * a)) = ((1 / 2 : ℝ) / (1 + ε)) * (z ^ 2 / a) := by
    rw [show a + ε * a = (1 + ε) * a by ring]
    field_simp [ha.ne', hplus.ne']
  have hrewrite₂ : z ^ 2 / (2 * (a - ε * a)) = ((1 / 2 : ℝ) / (1 - ε)) * (z ^ 2 / a) := by
    rw [show a - ε * a = (1 - ε) * a by ring]
    field_simp [ha.ne', hminus.ne']
  rw [hrewrite₁, hrewrite₂] at hb
  have h₁ := mul_le_mul_of_nonneg_right hlo (div_nonneg (sq_nonneg z) ha.le)
  have h₂ := mul_le_mul_of_nonneg_right hhi (div_nonneg (sq_nonneg z) ha.le)
  unfold xlogxRemainder
  exact abs_le.2 ⟨by linarith only [h₁, hb.1, sub_mul (1 / 2 : ℝ) ε (z ^ 2 / a)],
    by linarith only [h₂, hb.2, add_mul (1 / 2 : ℝ) ε (z ^ 2 / a)]⟩

private theorem spectralTangent_sum {z : SpectralArray} (hz : IsSpectralTangent z) :
    ∑ p, ∑ s, z p s = 0 :=
  ((colourPairEquiv.symm.sum_comp (fun p => ∑ s, z p s)).symm).trans (zeroMargins_sum _ hz.2)

private theorem log_weight_sub_uniform (p : ColourPair) (s : FactorSpectrum) :
    Real.log (factorSpectrumWeight s) - Real.log (uniformSpectralArray p s) = Real.log 8100 := by
  have he : uniformSpectralArray p s = factorSpectrumWeight s / 8100 := by
    change (1 / 9 : ℝ) * (factorSpectrumWeight s / 900) = _
    ring
  rw [he, Real.log_div (factorSpectrumWeight_pos s).ne' (by norm_num)]
  ring

private theorem factorEdgeMass_uniform (p : ColourPair) (i : Fin 4) :
    factorEdgeMass (uniformSpectralArray p) i = 5 / 36 := by
  change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) i = _
  rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
  norm_num

private theorem factorEdgeMass_uniform_add (z : SpectralArray) (p : ColourPair) (i : Fin 4) :
    factorEdgeMass ((uniformSpectralArray + z) p) i = 5 / 36 + factorEdgeMass (z p) i := by
  calc
    _ = factorEdgeMass (uniformSpectralArray p) i + factorEdgeMass (z p) i := by
      simp only [factorEdgeMass, Pi.add_apply, add_mul, sum_add_distrib]
    _ = _ := by rw [factorEdgeMass_uniform]

noncomputable def spectralQuadraticSize (z : SpectralArray) : ℝ :=
  (∑ p, ∑ s, (z p s) ^ 2 / uniformSpectralArray p s) +
    (1 / 2 : ℝ) * ∑ p, ∑ i, (factorEdgeMass (z p) i) ^ 2 / (5 / 36 : ℝ)

/-- The spectral Taylor error is at most the relative coordinate change times
the sum of the two unsigned quadratic terms. -/
theorem logSpectralObjective_uniform_quadratic {z : SpectralArray} (hz : IsSpectralTangent z)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hcoord : ∀ p s, |z p s| ≤ ε * uniformSpectralArray p s)
    (hedge : ∀ p i, |factorEdgeMass (z p) i| ≤ ε * (5 / 36 : ℝ)) :
    |logSpectralObjective (uniformSpectralArray + z) - uniformLogValue +
      (1 / 2 : ℝ) * negativeSpectralHessian z| ≤ ε * spectralQuadraticSize z := by
  let R (p : ColourPair) (s : FactorSpectrum) := xlogxRemainder (uniformSpectralArray p s) (z p s)
  let S (p : ColourPair) (i : Fin 4) := xlogxRemainder (5 / 36) (factorEdgeMass (z p) i)
  have hRow (p : ColourPair) :
      weightedEntropy ((uniformSpectralArray + z) p) factorSpectrumWeight -
          weightedEntropy (uniformSpectralArray p) factorSpectrumWeight +
        (1 / 2 : ℝ) * ∑ s, (z p s) ^ 2 / uniformSpectralArray p s =
      (Real.log 8100 - 1) * (∑ s, z p s) - ∑ s, R p s := by
    simp only [weightedEntropy, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    simp only [R, xlogxRemainder, Pi.add_apply]
    linear_combination (z p s) * log_weight_sub_uniform p s
  have hEdge (p : ColourPair) :
      (∑ i, factorEdgeMass ((uniformSpectralArray + z) p) i *
          Real.log (factorEdgeMass ((uniformSpectralArray + z) p) i)) -
        (∑ i : Fin 4, (5 / 36 : ℝ) * Real.log (5 / 36)) -
        (1 / 2 : ℝ) * ∑ i, (factorEdgeMass (z p) i) ^ 2 / (5 / 36 : ℝ) =
      (1 + Real.log (5 / 36)) * (∑ i, factorEdgeMass (z p) i) + ∑ i, S p i := by
    simp only [factorEdgeMass_uniform_add, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [S, xlogxRemainder]; ring
  have hRows := sum_congr (s₁ := (univ : Finset ColourPair)) rfl (fun p _ => hRow p)
  have hEdges := sum_congr (s₁ := (univ : Finset ColourPair)) rfl (fun p _ => hEdge p)
  have hT := spectralTangent_sum hz
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hT, mul_zero, zero_sub,
    factorEdgeMass_sum, zero_add] at hRows hEdges
  have hexact : logSpectralObjective (uniformSpectralArray + z) - uniformLogValue +
      (1 / 2 : ℝ) * negativeSpectralHessian z = -(∑ p, ∑ s, R p s) + (1 / 2 : ℝ) * ∑ p, ∑ i, S p i := by
    rw [← logSpectralObjective_uniform]
    simp only [logSpectralObjective, logFactor, negativeSpectralHessian, factorEdgeMass_uniform,
      sum_add_distrib, ← mul_sum]
    linear_combination hRows + (1 / 2 : ℝ) * hEdges
  rw [hexact]
  have hR (p : ColourPair) (s : FactorSpectrum) : |R p s| ≤ ε * (z p s ^ 2 / uniformSpectralArray p s) :=
    xlogxRemainder_abs_le (uniformSpectralArray_pos p s) hε₀ hε₁ (hcoord p s)
  have hS (p : ColourPair) (i : Fin 4) : |S p i| ≤ ε * (factorEdgeMass (z p) i ^ 2 / (5 / 36 : ℝ)) :=
    xlogxRemainder_abs_le (by norm_num) hε₀ hε₁ (hedge p i)
  have hR' : |∑ p, ∑ s, R p s| ≤ ε * ∑ p, ∑ s, z p s ^ 2 / uniformSpectralArray p s := by
    simp only [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun s _ => hR p s))
  have hS' : |∑ p, ∑ i, S p i| ≤ ε * ∑ p, ∑ i, factorEdgeMass (z p) i ^ 2 / (5 / 36 : ℝ) := by
    simp only [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => hS p i))
  have htri := abs_add_le (-(∑ p, ∑ s, R p s)) ((1 / 2 : ℝ) * ∑ p, ∑ i, S p i)
  rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  unfold spectralQuadraticSize
  exact htri.trans ((add_le_add hR' (mul_le_mul_of_nonneg_left hS' (by norm_num))).trans_eq (by ring))

end QEDE060
