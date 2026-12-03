import Solutions.QEDE060.LocalEdgeEncoding

/-!
# Uniqueness at uniform overlap and edge masses

The edge contributions are fixed. The strict relative entropy inequality
then identifies the unique maximizing law in each row.
-/

open Finset

namespace QEDE060

/-- Strict Gibbs inequality for two arrays of the same mass, with a positive reference. -/
theorem relative_log_sum_neg_of_ne {σ : Type*} [Fintype σ] {p q : σ → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 < q s) (hmass : ∑ s, p s = ∑ s, q s) (hne : p ≠ q) :
    (∑ s, p s * (Real.log (q s) - Real.log (p s))) < 0 := by
  have hstrict (s : σ) (hs : p s ≠ q s) :
      p s * (Real.log (q s) - Real.log (p s)) < q s - p s := by
    by_cases hz : p s = 0
    · simpa only [hz, zero_mul, sub_zero] using hq s
    have hpos : 0 < p s := lt_of_le_of_ne (hp s) (Ne.symm hz)
    have hratio : q s / p s ≠ 1 := by
      intro he
      apply hs
      simpa only [one_mul] using ((div_eq_iff hz).mp he).symm
    rw [← Real.log_div (hq s).ne' hz]
    calc
      _ < p s * (q s / p s - 1) :=
        mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (hq s) hpos) hratio) hpos
      _ = q s - p s := by field_simp
  have hterm (s : σ) : p s * (Real.log (q s) - Real.log (p s)) ≤ q s - p s := by
    rcases eq_or_ne (p s) (q s) with h | h
    · simp [h]
    · exact (hstrict s h).le
  have hdiff : ∃ s, p s ≠ q s := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨s, hs⟩ := hdiff
  calc
    _ < ∑ t, (q t - p t) :=
      sum_lt_sum (fun t _ => hterm t) ⟨s, mem_univ s, hstrict s hs⟩
    _ = 0 := by rw [sum_sub_distrib, hmass, sub_self]

private theorem uniform_reference_log (p : ColourPair) (s : FactorSpectrum) :
    Real.log (factorSpectrumWeight s) - Real.log (uniformSpectralArray p s) =
      Real.log 8100 := by
  have hu : uniformSpectralArray p s = factorSpectrumWeight s / 8100 := by
    change (1 / 9 : ℝ) * (factorSpectrumWeight s / 900) = factorSpectrumWeight s / 8100
    ring
  rw [hu, Real.log_div (factorSpectrumWeight_pos s).ne' (by norm_num)]
  ring

private theorem uniform_reference_pos (p : ColourPair) (s : FactorSpectrum) :
    0 < uniformSpectralArray p s :=
  mul_pos (by norm_num) (div_pos (factorSpectrumWeight_pos s) (by norm_num))

private theorem weightedEntropy_uniform_gap (a : FactorSpectrum → ℝ) (p : ColourPair)
    (hmass : ∑ s, a s = ∑ s, uniformSpectralArray p s) :
    weightedEntropy a factorSpectrumWeight -
      weightedEntropy (uniformSpectralArray p) factorSpectrumWeight =
        ∑ s, a s * (Real.log (uniformSpectralArray p s) - Real.log (a s)) := by
  have he : weightedEntropy a factorSpectrumWeight =
      (∑ s, a s * (Real.log (uniformSpectralArray p s) - Real.log (a s))) +
        (∑ s, a s) * Real.log 8100 := by
    unfold weightedEntropy
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [← uniform_reference_log p s]
    ring
  rw [he, hmass]
  simp only [weightedEntropy, uniform_reference_log, ← sum_mul, add_sub_cancel_right]

/-- Uniform overlap and uniform edge masses admit a unique maximizing spectral array. -/
theorem logSpectralObjective_lt_at_uniform_edges {d : SpectralArray}
    (hd : IsSpectralArray d uniformOverlap) (he : edgeVector d = LocalPeakGeometry.uniformEdges)
    (hne : d ≠ uniformSpectralArray) : logSpectralObjective d < uniformLogValue := by
  have hmass (p : ColourPair) : ∑ s, d p s = ∑ s, uniformSpectralArray p s :=
    (hd.overlap_sum p).trans (uniformSpectralArray_feasible.overlap_sum p).symm
  have hedge (p : ColourPair) (i : Fin 4) :
      factorEdgeMass (d p) i = factorEdgeMass (uniformSpectralArray p) i := by
    rw [← edgeVector_incident hd, he, ← edgeVector_uniform,
      edgeVector_incident uniformSpectralArray_feasible]
  have hstrict (p : ColourPair) (hp : d p ≠ uniformSpectralArray p) :
      logFactor (d p) < logFactor (uniformSpectralArray p) := by
    have h := relative_log_sum_neg_of_ne (hd.nonnegative p) (uniform_reference_pos p) (hmass p) hp
    rw [← weightedEntropy_uniform_gap (d p) p (hmass p)] at h
    simp only [logFactor, hedge]
    linarith only [h]
  have hle (p : ColourPair) : logFactor (d p) ≤ logFactor (uniformSpectralArray p) := by
    rcases eq_or_ne (d p) (uniformSpectralArray p) with h | h
    · rw [h]
    · exact (hstrict p h).le
  have hdiff : ∃ p, d p ≠ uniformSpectralArray p := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨p, hp⟩ := hdiff
  rw [← logSpectralObjective_uniform]
  exact sum_lt_sum (fun q _ => hle q) ⟨p, mem_univ p, hstrict p hp⟩

end QEDE060
