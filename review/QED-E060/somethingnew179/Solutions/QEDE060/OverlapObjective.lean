import Mathlib.Algebra.BigOperators.Fin
import Solutions.QEDE060.CoverCheck
import Solutions.QEDE060.WeightedEntropy

/-!
# The logarithmic overlap objective

The variables give the mass of each locally rainbow spectrum. The overlap
fixes their sums and consistency of the two ends of each edge.
-/

open Finset

namespace QEDE060

def spectrumSet : Finset SpectrumData.Spectrum := SpectrumData.spectra.toFinset

abbrev FactorSpectrum := ↥spectrumSet

private theorem spectra_nodup : SpectrumData.spectra.Nodup := by decide

instance : Nonempty FactorSpectrum := ⟨⟨(0, 1, 4, 0), by decide⟩⟩

def spectrumWeight (s : FactorSpectrum) : ℕ := SpectrumData.weight s

def spectrumCount (s : FactorSpectrum) (i : Fin 4) : ℕ := SpectrumData.coord i s

theorem spectrumWeight_pos (s : FactorSpectrum) : 0 < spectrumWeight s :=
  (by decide : ∀ s : FactorSpectrum, 0 < spectrumWeight s) s

theorem spectrumCount_sum (s : FactorSpectrum) : ∑ i, spectrumCount s i = 5 :=
  (by decide : ∀ s : FactorSpectrum, ∑ i, spectrumCount s i = 5) s

theorem spectrumWeight_sum : ∑ s : FactorSpectrum, spectrumWeight s = 900 := by decide

theorem spectrumWeightedCount_sum (i : Fin 4) :
    ∑ s : FactorSpectrum, spectrumWeight s * spectrumCount s i = 1125 :=
  (by decide : ∀ i : Fin 4, ∑ s : FactorSpectrum, spectrumWeight s * spectrumCount s i = 1125) i

noncomputable def factorSpectrumWeight (s : FactorSpectrum) : ℝ := spectrumWeight s

private theorem sum_spectrum (f : SpectrumData.Spectrum → ℝ) :
    (∑ s : FactorSpectrum, f s) = (SpectrumData.spectra.map f).sum :=
  (sum_coe_sort spectrumSet f).trans (List.sum_toFinset f spectra_nodup)

private theorem spectrumMonomial (x : Fin 4 → ℝ) (s : SpectrumData.Spectrum) :
    (∏ i : Fin 4, x i ^ SpectrumData.coord i s) = SpectrumData.realMonomial x s := by
  rw [Fin.prod_univ_four]
  rfl

theorem tiltPartition_eq_partition (x : Fin 4 → ℝ) :
    tiltPartition factorSpectrumWeight spectrumCount x = partition x := by
  rw [partition_eq_evaluateReal, tiltPartition]
  simp only [tiltWeight, factorSpectrumWeight, spectrumCount, spectrumWeight, spectrumMonomial,
    SpectrumData.evaluateReal, Nat.cast_one, mul_one]
  exact sum_spectrum fun s => (SpectrumData.weight s : ℝ) * SpectrumData.realMonomial x s

theorem firstMoment_eq_tiltCount (x : Fin 4 → ℝ) (i : Fin 4) :
    firstMoment x i = ∑ s, tiltWeight factorSpectrumWeight spectrumCount x s * spectrumCount s i := by
  rw [firstMoment_eq_evaluateReal]
  simp only [tiltWeight, factorSpectrumWeight, spectrumCount, spectrumWeight, spectrumMonomial,
    SpectrumData.evaluateReal, mul_right_comm]
  exact (sum_spectrum fun s =>
    (SpectrumData.weight s : ℝ) * SpectrumData.coord i s * SpectrumData.realMonomial x s).symm

abbrev SpectralArray := ColourPair → FactorSpectrum → ℝ

noncomputable def factorEdgeMass (d : FactorSpectrum → ℝ) (i : Fin 4) : ℝ :=
  ∑ s, d s * spectrumCount s i

noncomputable def spectralEdgeMass (d : SpectralArray) (p q : ColourPair) : ℝ :=
  if tangentAdjacent p q then factorEdgeMass (d p) (tangentSlot p q) else 0

structure IsSpectralArray (d : SpectralArray) (n : Overlap) : Prop where
  nonnegative : ∀ p s, 0 ≤ d p s
  overlap_sum : ∀ p, ∑ s, d p s = n p
  edge_symmetric : ∀ p q, spectralEdgeMass d p q = spectralEdgeMass d q p

noncomputable def logFactor (d : FactorSpectrum → ℝ) : ℝ :=
  weightedEntropy d factorSpectrumWeight +
    (1 / 2 : ℝ) * ∑ i, factorEdgeMass d i * Real.log (factorEdgeMass d i)

noncomputable def logSpectralObjective (d : SpectralArray) : ℝ := ∑ p, logFactor (d p)

theorem factorEdgeMass_nonneg {d : FactorSpectrum → ℝ} (hd : ∀ s, 0 ≤ d s) (i : Fin 4) :
    0 ≤ factorEdgeMass d i := sum_nonneg fun s _ => mul_nonneg (hd s) (by positivity)

theorem factorEdgeMass_sum (d : FactorSpectrum → ℝ) :
    ∑ i, factorEdgeMass d i = 5 * ∑ s, d s := by
  simp only [factorEdgeMass]
  rw [sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset FactorSpectrum)), mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, ← Nat.cast_sum, spectrumCount_sum, Nat.cast_ofNat, mul_comm]

theorem spectralEdgeMass_neighbour (d : SpectralArray) (p : ColourPair) (i : Fin 4) :
    spectralEdgeMass d p (tangentNeighbour p i) = factorEdgeMass (d p) i := by
  simp [spectralEdgeMass, tangentNeighbour_adjacent, tangentSlot_neighbour]

theorem spectralEdgeMass_nonneg {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n) :
    ∀ p q, 0 ≤ spectralEdgeMass d p q := by
  intro p q
  unfold spectralEdgeMass
  split
  · exact factorEdgeMass_nonneg (hd.nonnegative p) _
  · exact le_rfl

theorem spectralEdgeMass_allowed {d : SpectralArray} {p q : ColourPair}
    (h : 0 < spectralEdgeMass d p q) : tangentAdjacent p q := by
  by_contra hno
  simp [spectralEdgeMass, hno] at h

theorem sum_spectralEdgeMass_apply (d : SpectralArray) (p : ColourPair)
    (f : ℝ → ℝ) (hzero : f 0 = 0) :
    (∑ q, f (spectralEdgeMass d p q)) = ∑ i, f (factorEdgeMass (d p) i) := by
  classical
  let e : Fin 4 ↪ ColourPair := ⟨tangentNeighbour p, tangentNeighbour_injective p⟩
  calc
    _ = ∑ q ∈ univ.map e, f (spectralEdgeMass d p q) := by
      symm
      apply sum_subset (subset_univ _)
      intro q _ hq
      have hno : ¬ tangentAdjacent p q := by
        intro h
        exact hq (mem_map.mpr ⟨tangentSlot p q, mem_univ _, tangentNeighbour_slot p q h⟩)
      simp [spectralEdgeMass, hno, hzero]
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      exact congrArg f (spectralEdgeMass_neighbour d p i)

theorem IsSpectralArray.edge_sum {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (p : ColourPair) : ∑ q, spectralEdgeMass d p q = 5 * n p := by
  simpa only [id, factorEdgeMass_sum, hd.overlap_sum] using sum_spectralEdgeMass_apply d p id rfl

theorem factorEdgeMass_scale (n : ℝ) (p : FactorSpectrum → ℝ) (i : Fin 4) :
    factorEdgeMass (fun s => n * p s) i = n * factorEdgeMass p i := by
  simp only [factorEdgeMass, mul_sum, mul_assoc]

private theorem mul_log_mul (n v : ℝ) (hn : n ≠ 0) :
    (n * v) * Real.log (n * v) = n * (v * Real.log v) + (n * v) * Real.log n := by
  by_cases hv : v = 0
  · simp [hv]
  rw [Real.log_mul hn hv]
  ring

private theorem weightedEntropy_scale (n : ℝ) (hn : n ≠ 0) (p : FactorSpectrum → ℝ)
    (hp : ∑ s, p s = 1) :
    weightedEntropy (fun s => n * p s) factorSpectrumWeight =
      n * weightedEntropy p factorSpectrumWeight - n * Real.log n := by
  calc
    _ = (∑ s, n * (p s * (Real.log (factorSpectrumWeight s) - Real.log (p s)))) -
        ∑ s, (n * p s) * Real.log n := by
      simp only [weightedEntropy, ← sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      rw [mul_sub, mul_log_mul n (p s) hn]
      ring
    _ = _ := by
      rw [← sum_mul, ← mul_sum, ← mul_sum, hp, mul_one]
      rfl

/-- Normalizing a factor of mass `n` extracts the overlap entropy term. -/
theorem logFactor_scale (n : ℝ) (hn : n ≠ 0) (p : FactorSpectrum → ℝ)
    (hp : ∑ s, p s = 1) :
    logFactor (fun s => n * p s) = logFactor p * n + (3 / 2 : ℝ) * (n * Real.log n) := by
  have hmass : ∑ i, factorEdgeMass p i = 5 := by rw [factorEdgeMass_sum, hp, mul_one]
  unfold logFactor
  simp only [weightedEntropy_scale n hn p hp, factorEdgeMass_scale, mul_log_mul n _ hn,
    sum_add_distrib, ← mul_sum, ← sum_mul, hmass]
  ring

noncomputable def uniformSpectrumProbability (s : FactorSpectrum) : ℝ :=
  factorSpectrumWeight s / 900

theorem factorSpectrumWeight_pos (s : FactorSpectrum) : 0 < factorSpectrumWeight s := by
  change (0 : ℝ) < (spectrumWeight s : ℝ)
  exact_mod_cast spectrumWeight_pos s

theorem uniformSpectrumProbability_sum : ∑ s, uniformSpectrumProbability s = 1 := by
  simp only [uniformSpectrumProbability, factorSpectrumWeight, div_eq_mul_inv, ← sum_mul,
    ← Nat.cast_sum, spectrumWeight_sum]
  norm_num

theorem uniformSpectrumProbability_mean (i : Fin 4) :
    factorEdgeMass uniformSpectrumProbability i = 5 / 4 := by
  simp only [factorEdgeMass, uniformSpectrumProbability, factorSpectrumWeight, div_eq_mul_inv,
    mul_right_comm _ ((900 : ℝ)⁻¹), ← sum_mul, ← Nat.cast_mul, ← Nat.cast_sum,
    spectrumWeightedCount_sum]
  norm_num

noncomputable def uniformSpectralArray : SpectralArray :=
  fun _ s => (1 / 9 : ℝ) * uniformSpectrumProbability s

theorem uniformSpectralArray_feasible : IsSpectralArray uniformSpectralArray uniformOverlap := by
  refine ⟨fun p s => ?_, fun p => ?_, fun p q => ?_⟩
  · exact mul_nonneg (by norm_num) (div_nonneg (factorSpectrumWeight_pos s).le (by norm_num))
  · change (∑ s, (1 / 9 : ℝ) * uniformSpectrumProbability s) = 1 / 9
    rw [← mul_sum, uniformSpectrumProbability_sum, mul_one]
  · have hs : tangentAdjacent p q ↔ tangentAdjacent q p := by
      simp [tangentAdjacent, ne_comm]
    have hmass (r : ColourPair) (i : Fin 4) :
        factorEdgeMass (uniformSpectralArray r) i = (1 / 9 : ℝ) * (5 / 4) := by
      change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) i = _
      rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
    simp only [spectralEdgeMass, hmass, hs]

theorem logFactor_uniform_eq : logFactor uniformSpectrumProbability =
    Real.log 900 + (5 / 2 : ℝ) * Real.log (5 / 4) := by
  have hentropy : weightedEntropy uniformSpectrumProbability factorSpectrumWeight = Real.log 900 := by
    calc
      _ = ∑ s, uniformSpectrumProbability s * Real.log 900 := by
        unfold weightedEntropy
        apply sum_congr rfl
        intro s _
        rw [show uniformSpectrumProbability s = factorSpectrumWeight s / 900 from rfl,
          Real.log_div (factorSpectrumWeight_pos s).ne' (by norm_num)]
        ring
      _ = _ := by rw [← sum_mul, uniformSpectrumProbability_sum, one_mul]
  simp only [logFactor, hentropy, uniformSpectrumProbability_mean, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem logSpectralObjective_uniform : logSpectralObjective uniformSpectralArray = uniformLogValue := by
  have hfactor (p : ColourPair) : logFactor (uniformSpectralArray p) =
      logFactor uniformSpectrumProbability * (1 / 9 : ℝ) + (3 / 2 : ℝ) * ((1 / 9 : ℝ) * Real.log (1 / 9)) := by
    change logFactor (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) = _
    exact logFactor_scale _ (by norm_num) _ uniformSpectrumProbability_sum
  simp only [logSpectralObjective, hfactor, logFactor_uniform_eq, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_prod, nsmul_eq_mul, Real.log_div (by norm_num : (5 : ℝ) ≠ 0)
      (by norm_num : (4 : ℝ) ≠ 0), Real.log_div one_ne_zero (by norm_num : (9 : ℝ) ≠ 0),
    Real.log_one, zero_sub, uniformLogValue]
  ring

end QEDE060
