import Solutions.QEDE060.BalancedSecondMoment
import Solutions.QEDE060.CoarseStirling

/-!
# Normalizing a discrete second-moment histogram
-/

open Finset
open scoped Nat

namespace QEDE060.DoubleRainbow

variable {m : ℕ}

noncomputable def normalizedSpectralHistogram (h : JointHistogram m) : SpectralArray :=
  fun p s => (histogramCount h (p, s) : ℝ) / (6 * m : ℕ)

noncomputable def normalizedHistogramOverlap (h : JointHistogram m) : Overlap :=
  fun p => ∑ s, normalizedSpectralHistogram h p s

private def colourHistogram (h : JointHistogram m) (p : ColourPair) : ℕ :=
  ∑ s, histogramCount h (p, s)

theorem histogramCount_sum (h : JointHistogram m) : ∑ l : JointLabel, histogramCount h l = 6 * m :=
  h.property.trans (Fintype.card_fin _)

private theorem histogramMargins_row {h : JointHistogram m} (hb : histogramHasBalancedMargins h)
    (i : Fin 3) : (∑ j : Fin 3, colourHistogram h (i, j)) = 2 * m := by
  have hr := hb.1 i
  rw [Fintype.sum_prod_type] at hr
  have he (p : ColourPair) : (∑ s, if p.1 = i then histogramCount h (p, s) else 0) =
      if p.1 = i then colourHistogram h p else 0 := by
    by_cases hp : p.1 = i <;> simp [hp, colourHistogram]
  simp_rw [he] at hr
  rw [Fintype.sum_prod_type] at hr
  have he' (a : Fin 3) : (∑ j : Fin 3, if a = i then colourHistogram h (a, j) else 0) =
      if a = i then ∑ j : Fin 3, colourHistogram h (a, j) else 0 := by
    by_cases ha : a = i <;> simp [ha]
  simp_rw [he'] at hr
  simpa only [sum_ite_eq', mem_univ, if_true] using hr

private theorem histogramMargins_column {h : JointHistogram m} (hb : histogramHasBalancedMargins h)
    (j : Fin 3) : (∑ i : Fin 3, colourHistogram h (i, j)) = 2 * m := by
  have hr := hb.2 j
  rw [Fintype.sum_prod_type] at hr
  have he (p : ColourPair) : (∑ s, if p.2 = j then histogramCount h (p, s) else 0) =
      if p.2 = j then colourHistogram h p else 0 := by
    by_cases hp : p.2 = j <;> simp [hp, colourHistogram]
  simp_rw [he] at hr
  rw [Fintype.sum_prod_type, sum_comm] at hr
  have he' (b : Fin 3) : (∑ i : Fin 3, if b = j then colourHistogram h (i, b) else 0) =
      if b = j then ∑ i : Fin 3, colourHistogram h (i, b) else 0 := by
    by_cases hb : b = j <;> simp [hb]
  simp_rw [he'] at hr
  simpa only [sum_ite_eq', mem_univ, if_true] using hr

private theorem normalizedHistogramOverlap_eq (h : JointHistogram m) (p : ColourPair) :
    normalizedHistogramOverlap h p = (colourHistogram h p : ℝ) / (6 * m : ℕ) := by
  simp only [normalizedHistogramOverlap, normalizedSpectralHistogram, colourHistogram,
    div_eq_mul_inv, ← sum_mul, Nat.cast_sum]

theorem normalizedHistogramOverlap_isOverlap (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) : IsOverlap (normalizedHistogramOverlap h) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ratio : (↑(2 * m : ℕ) : ℝ) / (↑(6 * m : ℕ) : ℝ) = 1 / 3 := by
    push_cast
    field_simp [hm'.ne']
    norm_num
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · rw [normalizedHistogramOverlap_eq]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · calc
      _ = (↑(∑ j : Fin 3, colourHistogram h (i, j)) : ℝ) / (6 * m : ℕ) := by
        simp only [normalizedHistogramOverlap_eq, div_eq_mul_inv, ← sum_mul, Nat.cast_sum]
      _ = _ := by rw [histogramMargins_row hb]; exact ratio
  · calc
      _ = (↑(∑ i : Fin 3, colourHistogram h (i, j)) : ℝ) / (6 * m : ℕ) := by
        simp only [normalizedHistogramOverlap_eq, div_eq_mul_inv, ← sum_mul, Nat.cast_sum]
      _ = _ := by rw [histogramMargins_column hb]; exact ratio

theorem histogramEdgeMass_coords {h : JointHistogram m} {p q : ColourPair} (he : tangentAdjacent p q) :
    histogramEdgeMass h p q = ∑ s, histogramCount h (p, s) * spectrumCount s (tangentSlot p q) := by
  rw [histogramEdgeMass, if_pos he, Fintype.sum_prod_type]
  have hrow (r : ColourPair) :
      (∑ s, histogramCount h (r, s) * (if r = p then spectrumCount s (tangentSlot p q) else 0)) =
        if r = p then ∑ s, histogramCount h (r, s) * spectrumCount s (tangentSlot p q) else 0 := by
    by_cases hr : r = p <;> simp [hr]
  simp_rw [hrow]
  simp only [sum_ite_eq', mem_univ, if_true]

theorem normalizedSpectralHistogram_edgeMass (h : JointHistogram m) (p q : ColourPair) :
    spectralEdgeMass (normalizedSpectralHistogram h) p q = (histogramEdgeMass h p q : ℝ) / (6 * m : ℕ) := by
  by_cases he : tangentAdjacent p q
  · rw [spectralEdgeMass, if_pos he, histogramEdgeMass_coords he]
    simp only [factorEdgeMass, normalizedSpectralHistogram, div_eq_mul_inv,
      Nat.cast_sum, Nat.cast_mul]
    rw [sum_mul]
    exact sum_congr rfl fun s _ => by ring
  · simp [spectralEdgeMass, histogramEdgeMass, he]

theorem normalizedSpectralHistogram_feasible {h : JointHistogram m} (hr : histogramReciprocal h) :
    IsSpectralArray (normalizedSpectralHistogram h) (normalizedHistogramOverlap h) :=
  ⟨fun p s => by unfold normalizedSpectralHistogram; positivity,
    fun _ => rfl, fun p q => by simp only [normalizedSpectralHistogram_edgeMass, hr p q]⟩

private theorem histogramMatchingMass_pair_map {h : JointHistogram m} (hr : histogramReciprocal h)
    {f : ℕ → ℝ} (hzero : f 0 = 0) (p q : ColourPair) :
    f (histogramMatchingMass h (p, q)) + f (histogramMatchingMass h (q, p)) = f (histogramEdgeMass h p q) := by
  rcases lt_trichotomy (tangentColourIndex p) (tangentColourIndex q) with hlt | heq | hgt
  · simp [histogramMatchingMass, hlt, not_lt_of_gt hlt, hzero]
  · have hinj : Function.Injective tangentColourIndex := by decide
    have h : p = q := hinj heq
    subst q
    simp [histogramMatchingMass, histogramEdgeMass, tangentAdjacent, hzero]
  · simp [histogramMatchingMass, hgt, not_lt_of_gt hgt, hr q p, hzero]

theorem sum_matchingMass_eq_half_directed {h : JointHistogram m} (hr : histogramReciprocal h)
    {f : ℕ → ℝ} (hzero : f 0 = 0) :
    (2 : ℝ) * (∑ k : EdgeColours, f (histogramMatchingMass h k)) =
      ∑ k : EdgeColours, f (histogramEdgeMass h k.1 k.2) := by
  have hswap : (∑ k : EdgeColours, f (histogramMatchingMass h k.swap)) =
      ∑ k : EdgeColours, f (histogramMatchingMass h k) :=
    (Equiv.prodComm ColourPair ColourPair).sum_comp (fun k => f (histogramMatchingMass h k))
  calc
    _ = (∑ k : EdgeColours, f (histogramMatchingMass h k)) +
        (∑ k : EdgeColours, f (histogramMatchingMass h k.swap)) := by rw [hswap, two_mul]
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ⟨p, q⟩ _ => histogramMatchingMass_pair_map hr hzero p q

theorem histogramDirectedMass_sum (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    (∑ k : EdgeColours, (histogramEdgeMass h k.1 k.2 : ℝ)) = 5 * (↑(6 * m : ℕ) : ℝ) := by
  let N := (↑(6 * m : ℕ) : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos (by decide : 0 < 6) hm
  have ho := normalizedHistogramOverlap_isOverlap hm hb
  have hd := normalizedSpectralHistogram_feasible hr
  have ht : ∑ p, normalizedHistogramOverlap h p = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [ho.2.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using (by norm_num : (3 : ℝ) * (1 / 3) = 1)
  apply (div_eq_iff hN.ne').mp
  calc
    _ = ∑ p, ∑ q, spectralEdgeMass (normalizedSpectralHistogram h) p q := by
      simp only [normalizedSpectralHistogram_edgeMass, Fintype.sum_prod_type, div_eq_mul_inv, ← sum_mul, N]
    _ = 5 := by simp only [hd.edge_sum, ← mul_sum, ht, mul_one]

private theorem scale_mul_log_quotient {N : ℝ} (hN : N ≠ 0) (z : ℝ) :
    N * ((z / N) * Real.log (z / N)) = z * Real.log z - z * Real.log N := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Real.log_div hz hN, ← mul_assoc, mul_div_cancel₀ _ hN, mul_sub]

/-- The real objective is the entropy part of the logarithm of each histogram summand. -/
theorem logSpectralObjective_scaled_eq (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h) :
    let N := (↑(6 * m : ℕ) : ℝ)
    N * logSpectralObjective (normalizedSpectralHistogram h) =
      (∑ l : JointLabel, ((histogramCount h l : ℝ) * Real.log (spectrumWeight l.2) -
        (histogramCount h l : ℝ) * Real.log (histogramCount h l))) + N * Real.log N +
      (∑ k : EdgeColours, (histogramMatchingMass h k : ℝ) * Real.log (histogramMatchingMass h k)) -
      (5 / 2 : ℝ) * N * Real.log N := by
  let N := (↑(6 * m : ℕ) : ℝ)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Nat.mul_ne_zero (by decide : (6 : ℕ) ≠ 0) hm.ne')
  have hweights (p : ColourPair) : N * weightedEntropy (normalizedSpectralHistogram h p) factorSpectrumWeight =
      ∑ s, ((histogramCount h (p, s) : ℝ) * Real.log (spectrumWeight s) -
        (histogramCount h (p, s) : ℝ) * Real.log (histogramCount h (p, s)) +
        (histogramCount h (p, s) : ℝ) * Real.log N) := by
    rw [weightedEntropy, mul_sum]
    apply sum_congr rfl
    intro s _
    let z := (histogramCount h (p, s) : ℝ)
    change N * ((z / N) * (Real.log (spectrumWeight s) - Real.log (z / N))) =
      z * Real.log (spectrumWeight s) - z * Real.log z + z * Real.log N
    rw [mul_sub, mul_sub, ← mul_assoc N, mul_div_cancel₀ z hN, scale_mul_log_quotient hN]
    ring
  have hW : N * (∑ p, weightedEntropy (normalizedSpectralHistogram h p) factorSpectrumWeight) =
      (∑ l : JointLabel, ((histogramCount h l : ℝ) * Real.log (spectrumWeight l.2) -
        (histogramCount h l : ℝ) * Real.log (histogramCount h l))) + N * Real.log N := by
    rw [mul_sum]
    simp_rw [hweights]
    let f (l : JointLabel) := (histogramCount h l : ℝ) * Real.log (spectrumWeight l.2) -
      (histogramCount h l : ℝ) * Real.log (histogramCount h l) + (histogramCount h l : ℝ) * Real.log N
    change (∑ p, ∑ s, f (p, s)) = _
    rw [← Fintype.sum_prod_type f]
    dsimp only [f]
    rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, histogramCount_sum]
  let xlogx (x : ℝ) := x * Real.log x
  have hEdge : N * (∑ p, ∑ i, xlogx (factorEdgeMass (normalizedSpectralHistogram h p) i)) =
      (∑ k : EdgeColours, xlogx (histogramEdgeMass h k.1 k.2 : ℝ)) - 5 * N * Real.log N := by
    simp_rw [← sum_spectralEdgeMass_apply (normalizedSpectralHistogram h) _ xlogx (by simp [xlogx]),
      normalizedSpectralHistogram_edgeMass]
    let f (k : EdgeColours) := xlogx ((histogramEdgeMass h k.1 k.2 : ℝ) / N)
    change N * (∑ p, ∑ q, f (p, q)) = _
    rw [← Fintype.sum_prod_type f, mul_sum]
    have hpoint (k : EdgeColours) : N * xlogx ((histogramEdgeMass h k.1 k.2 : ℝ) / N) =
        xlogx (histogramEdgeMass h k.1 k.2 : ℝ) - (histogramEdgeMass h k.1 k.2 : ℝ) * Real.log N :=
      scale_mul_log_quotient hN _
    dsimp only [f]
    simp_rw [hpoint]
    rw [sum_sub_distrib, ← sum_mul, histogramDirectedMass_sum hm hb hr]
  have hMatch := sum_matchingMass_eq_half_directed hr (f := fun z => xlogx z) (by simp [xlogx])
  change N * (∑ p, logFactor (normalizedSpectralHistogram h p)) = _
  simp only [logFactor, sum_add_distrib, ← mul_sum, mul_add, mul_left_comm N]
  rw [hW, hEdge, ← hMatch]
  dsimp only [xlogx, N]
  ring

end QEDE060.DoubleRainbow
