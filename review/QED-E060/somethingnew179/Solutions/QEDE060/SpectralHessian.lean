import Solutions.QEDE060.LocalEntropyAssembly

/-!
# Uniform quadratic form for variations of spectral masses

The row estimate is the weighted square of the residual after projecting on
the constant and centered count coordinates.
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalSpectrumLaw QEDE060.LocalPeakQuantitative

namespace QEDE060

noncomputable def centeredFactorChange (z : FactorSpectrum → ℝ) (i : Fin 4) : ℝ :=
  factorEdgeMass z i - (5 / 4 : ℝ) * (∑ s, z s)

theorem centeredFactorChange_sum (z : FactorSpectrum → ℝ) : ∑ i, centeredFactorChange z i = 0 := by
  simp only [centeredFactorChange, sum_sub_distrib, factorEdgeMass_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem uniformFactorQuadratic_lower (z : FactorSpectrum → ℝ) :
    (∑ s, z s) ^ 2 + inverseQuadratic (centeredFactorChange z) ≤
      ∑ s, (z s) ^ 2 / uniformSpectrumProbability s := by
  let w (s : SpectrumIndex) := z (spectrumIndexEquiv s)
  let a := ∑ s, z s
  let δ := centeredFactorChange z
  let t (s : SpectrumIndex) := a + score δ s
  have hsum : ∑ s, w s = a := spectrumIndexEquiv.sum_comp z
  have hz : ∑ i, δ i = 0 := centeredFactorChange_sum z
  have hmoment (i : Fin 4) : ∑ s, w s * centeredSpectrum s i = δ i := by
    simp only [centeredSpectrum_eq_count, mul_sub, sum_sub_distrib, ← sum_mul, hsum]
    have h := spectrumIndexEquiv.sum_comp (fun s => z s * (spectrumCount s i : ℝ))
    change (∑ s, w s * (spectrumCount (spectrumIndexEquiv s) i : ℝ)) = factorEdgeMass z i at h
    rw [h]
    dsimp [δ, centeredFactorChange, a]
    ring
  have hscore : (∑ s, w s * score δ s) = inverseQuadratic δ := by
    simp only [score, mul_sum, ← mul_assoc]
    rw [sum_comm (s := (univ : Finset SpectrumIndex)) (t := (univ : Finset (Fin 4)))]
    simp only [← sum_mul, hmoment, inverseQuadratic]
  have hlinear : ∑ s, w s * t s = a ^ 2 + inverseQuadratic δ := by
    simp only [t, mul_add, sum_add_distrib, ← sum_mul, hsum, hscore]
    ring
  have hquadratic : (∑ s, uniformLaw s * t s ^ 2) = a ^ 2 + inverseQuadratic δ := by
    calc
      _ = ∑ s, (a ^ 2 * uniformLaw s + 2 * a * (uniformLaw s * score δ s) +
          uniformLaw s * score δ s ^ 2) := by
        exact sum_congr rfl fun s _ => by dsimp [t]; ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, uniformLaw_sum, score_mean, score_variance δ hz,
          mul_one, mul_zero, add_zero]
  have hterm (s : SpectrumIndex) : 2 * (w s * t s) - uniformLaw s * t s ^ 2 ≤
      w s ^ 2 / uniformLaw s := by
    apply (le_div_iff₀ (uniformLaw_pos s)).2
    nlinarith only [sq_nonneg (w s - uniformLaw s * t s)]
  have htotal := sum_le_sum (s := univ) (fun s _ => hterm s)
  simp only [sum_sub_distrib, ← mul_sum, hlinear, hquadratic] at htotal
  have hweighted : ∑ s, w s ^ 2 / uniformLaw s = ∑ s, z s ^ 2 / uniformSpectrumProbability s := by
    simp only [uniformLaw_eq_probability, w]
    exact spectrumIndexEquiv.sum_comp (fun s => z s ^ 2 / uniformSpectrumProbability s)
  rw [hweighted] at htotal
  linarith only [htotal]

noncomputable def negativeSpectralHessian (d : SpectralArray) : ℝ :=
  (∑ p, ∑ s, (d p s) ^ 2 / uniformSpectralArray p s) -
    (1 / 2 : ℝ) * ∑ p, ∑ i, (factorEdgeMass (d p) i) ^ 2 / (5 / 36 : ℝ)

def IsSpectralTangent (d : SpectralArray) : Prop :=
  (∀ p q, spectralEdgeMass d p q = spectralEdgeMass d q p) ∧
    LocalPeakGeometry.ZeroMargins (fun v => ∑ s, d (decodeColourPair v) s)

theorem spectralTangent_incident {d : SpectralArray} (hd : IsSpectralTangent d)
    (v : Fin 9) (i : Fin 4) :
    edgeVector d (incident v i) = factorEdgeMass (d (decodeColourPair v)) i := by
  simpa only [encode_decode_colourPair] using
    edgeVector_incident_of_symmetric hd.1 (decodeColourPair v) i

theorem spectralTangent_degree {d : SpectralArray} (hd : IsSpectralTangent d) (v : Fin 9) :
    degreeChange (edgeVector d) v = ∑ s, d (decodeColourPair v) s := by
  simp only [degreeChange, spectralTangent_incident hd, factorEdgeMass_sum]
  ring

private theorem incident_sum_sq (u : Fin 18 → ℝ) (v : Fin 9) :
    (∑ i, u (incident v i) ^ 2) = rowNormSq (rowDeviation u v) + (25 / 4 : ℝ) * degreeChange u v ^ 2 := by
  let z := rowDeviation u v
  let a := degreeChange u v
  have hcoord (i : Fin 4) : u (incident v i) = z i + (5 / 4 : ℝ) * a := by
    dsimp [z, a, rowDeviation]
    ring
  calc
    _ = ∑ i, (z i ^ 2 + (5 / 2 : ℝ) * a * z i + (25 / 16 : ℝ) * a ^ 2) := by
      apply sum_congr rfl
      intro i _
      rw [hcoord]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, rowNormSq, z, rowDeviation_sum, mul_zero, add_zero,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, a]
      ring

theorem negativeSpectralHessian_ge_edges {d : SpectralArray} (hd : IsSpectralTangent d) :
    negativeHessian (edgeVector d) ≤ negativeSpectralHessian d := by
  let u := edgeVector d
  let z (v : Fin 9) := rowDeviation u v
  let a (v : Fin 9) := degreeChange u v
  have harray (v : Fin 9) : centeredFactorChange (d (decodeColourPair v)) = z v := by
    funext i
    simp only [centeredFactorChange, z, rowDeviation, u, spectralTangent_incident hd, spectralTangent_degree hd]
  have hrow (v : Fin 9) : 9 * (a v ^ 2 + inverseQuadratic (z v)) ≤
      ∑ s, d (decodeColourPair v) s ^ 2 / uniformSpectralArray (decodeColourPair v) s := by
    have h := uniformFactorQuadratic_lower (d (decodeColourPair v))
    rw [← spectralTangent_degree hd v, harray v] at h
    have hscale : (∑ s, d (decodeColourPair v) s ^ 2 / uniformSpectralArray (decodeColourPair v) s) =
        9 * ∑ s, d (decodeColourPair v) s ^ 2 / uniformSpectrumProbability s := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      have hpos : 0 < uniformSpectrumProbability s := div_pos (factorSpectrumWeight_pos s) (by norm_num)
      change d (decodeColourPair v) s ^ 2 / ((1 / 9 : ℝ) * uniformSpectrumProbability s) = _
      field_simp [hpos.ne']
    rw [hscale]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hsum := sum_le_sum (s := univ) fun v _ => hrow v
  have hchange (f : ColourPair → ℝ) : (∑ p, f p) = (∑ v, f (decodeColourPair v)) :=
    (colourPairEquiv.symm.sum_comp f).symm
  have hsquare : (1 / 2 : ℝ) * (∑ p, ∑ i, (factorEdgeMass (d p) i) ^ 2 / (5 / 36 : ℝ)) =
      (18 / 5 : ℝ) * ∑ v, (rowNormSq (z v) + (25 / 4 : ℝ) * a v ^ 2) := by
    rw [hchange (fun p => ∑ i, (factorEdgeMass (d p) i) ^ 2 / (5 / 36 : ℝ))]
    simp_rw [← spectralTangent_incident hd, div_eq_mul_inv, ← sum_mul, incident_sum_sq]
    dsimp only [u, z, a]
    ring
  rw [negativeHessian_rows, negativeSpectralHessian, hsquare,
    hchange (fun p => ∑ s, (d p s) ^ 2 / uniformSpectralArray p s)]
  simp only [rowEnergy_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum ⊢
  linear_combination hsum

theorem uniformSpectralArray_pos (p : ColourPair) (s : FactorSpectrum) : 0 < uniformSpectralArray p s :=
  mul_pos (by norm_num) (div_pos (factorSpectrumWeight_pos s) (by norm_num))

theorem negativeSpectralHessian_pos {d : SpectralArray} (hd : IsSpectralTangent d) (hne : d ≠ 0) :
    0 < negativeSpectralHessian d := by
  by_cases hu : edgeVector d = 0
  · have hrow (p : ColourPair) (i : Fin 4) : factorEdgeMass (d p) i = 0 := by
      rw [← edgeVector_incident_of_symmetric hd.1, hu]
      rfl
    have hne' : ¬ ∀ p s, d p s = 0 := fun h => hne (funext fun p => funext (h p))
    obtain ⟨p, hp⟩ := not_forall.mp hne'
    obtain ⟨s, hs⟩ := not_forall.mp hp
    have hterm (p : ColourPair) (s : FactorSpectrum) : 0 ≤ d p s ^ 2 / uniformSpectralArray p s :=
      div_nonneg (sq_nonneg _) (uniformSpectralArray_pos p s).le
    have hpos : 0 < (∑ q, ∑ t, d q t ^ 2 / uniformSpectralArray q t) := by
      exact (div_pos (sq_pos_of_ne_zero hs) (uniformSpectralArray_pos p s)).trans_le
        ((single_le_sum (fun t _ => hterm p t) (mem_univ s)).trans
          (single_le_sum (fun q _ => sum_nonneg fun t _ => hterm q t) (mem_univ p)))
    simpa [negativeSpectralHessian, hrow] using hpos
  · have hconstraint := edge_margin_tangent_of_degree hd.2 (spectralTangent_degree hd)
    have hne' : ¬ ∀ e, edgeVector d e = 0 := fun h => hu (funext h)
    obtain ⟨e, he⟩ := not_forall.mp hne'
    have hnorm : 0 < ∑ j, edgeVector d j ^ 2 := (sq_pos_of_ne_zero he).trans_le
      (single_le_sum (fun j _ => sq_nonneg (edgeVector d j)) (mem_univ e))
    have hpos := mul_pos (by norm_num : (0 : ℝ) < 9 / 20) hnorm
    exact hpos.trans_le ((negativeHessian_ge (edgeVector d) hconstraint).trans
      (negativeSpectralHessian_ge_edges hd))

end QEDE060
