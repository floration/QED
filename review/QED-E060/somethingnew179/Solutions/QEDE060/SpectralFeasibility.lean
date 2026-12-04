import Solutions.QEDE060.OverlapObjective
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Feasibility and attainment at every overlap

At a permutation vertex, the two permitted neighbours receive counts two
and three in either order. These vertex arrays combine linearly with the
Birkhoff weights. The feasible set is compact and its objective continuous.
-/

open Finset

namespace QEDE060

private abbrev onPermutation (k : Fin 6) (p : ColourPair) : Prop :=
  permutationTable k p.1 = p.2

private def vertexNumerator (k : Fin 6) (p : ColourPair) (s : FactorSpectrum) : ℕ :=
  if onPermutation k p ∧ (∀ i, if onPermutation k (tangentNeighbour p i) then
    spectrumCount s i = 2 ∨ spectrumCount s i = 3 else spectrumCount s i = 0)
  then 1 else 0

private theorem vertexNumerator_sum :
    ∀ k p, ∑ s, vertexNumerator k p s = if onPermutation k p then 2 else 0 := by decide

private theorem vertexNumerator_weightedSum :
    ∀ k p i, ∑ s, vertexNumerator k p s * spectrumCount s i =
      if onPermutation k p ∧ onPermutation k (tangentNeighbour p i) then 5 else 0 := by decide

private noncomputable def vertexSpectralArray (k : Fin 6) : SpectralArray :=
  fun p s => (vertexNumerator k p s : ℝ) / 6

private theorem vertexSpectralArray_factorEdgeMass (k : Fin 6) (p : ColourPair) (i : Fin 4) :
    factorEdgeMass (vertexSpectralArray k p) i =
      if onPermutation k p ∧ onPermutation k (tangentNeighbour p i) then 5 / 6 else 0 := by
  simp only [factorEdgeMass, vertexSpectralArray, div_mul_eq_mul_div, ← sum_div,
    ← Nat.cast_mul, ← Nat.cast_sum, vertexNumerator_weightedSum]
  split_ifs <;> norm_num

private theorem vertexSpectralArray_edgeMass (k : Fin 6) (p q : ColourPair) :
    spectralEdgeMass (vertexSpectralArray k) p q =
      if tangentAdjacent p q ∧ onPermutation k p ∧ onPermutation k q then 5 / 6 else 0 := by
  by_cases h : tangentAdjacent p q
  · simp only [spectralEdgeMass, h, if_true, vertexSpectralArray_factorEdgeMass,
      tangentNeighbour_slot p q h, true_and]
  · simp [spectralEdgeMass, h]

private theorem vertexSpectralArray_feasible (k : Fin 6) :
    IsSpectralArray (vertexSpectralArray k) (permutationOverlap k) := by
  refine ⟨fun p s => by unfold vertexSpectralArray; positivity, ?_, ?_⟩
  · intro p
    simp only [vertexSpectralArray, ← sum_div, ← Nat.cast_sum, vertexNumerator_sum,
      permutationOverlap]
    split_ifs <;> norm_num
  · intro p q
    simp [vertexSpectralArray_edgeMass, tangentAdjacent, ne_comm, and_assoc,
      and_comm]

private theorem spectralEdgeMass_mixture (w : Fin 6 → ℝ) (d : Fin 6 → SpectralArray)
    (p q : ColourPair) :
    spectralEdgeMass (fun r s => ∑ k, w k * d k r s) p q =
      ∑ k, w k * spectralEdgeMass (d k) p q := by
  by_cases h : tangentAdjacent p q
  · simp only [spectralEdgeMass, if_pos h, factorEdgeMass, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  · simp [spectralEdgeMass, h]

/-- Every normalized overlap has a feasible spectral array. -/
theorem isOverlap_has_spectralArray {n : Overlap} (hn : IsOverlap n) :
    ∃ d : SpectralArray, IsSpectralArray d n := by
  obtain ⟨w, hw, _, rfl⟩ := isOverlap_has_weights hn
  refine ⟨fun p s => ∑ k, w k * vertexSpectralArray k p s, ⟨?_, ?_, ?_⟩⟩
  · intro p s
    exact sum_nonneg fun k _ => mul_nonneg (hw k) ((vertexSpectralArray_feasible k).nonnegative p s)
  · intro p
    rw [sum_comm]
    simp only [overlapMixture, ← mul_sum, (vertexSpectralArray_feasible _).overlap_sum]
  · intro p q
    simp only [spectralEdgeMass_mixture, (vertexSpectralArray_feasible _).edge_symmetric p q]

private theorem continuous_factorEdgeMass (p : ColourPair) (i : Fin 4) :
    Continuous fun d : SpectralArray => factorEdgeMass (d p) i := by
  unfold factorEdgeMass
  exact continuous_finsetSum _ fun s _ => (continuous_apply_apply p s).mul continuous_const

theorem continuous_spectralEdgeMass (p q : ColourPair) :
    Continuous fun d : SpectralArray => spectralEdgeMass d p q := by
  by_cases h : tangentAdjacent p q
  · simpa only [spectralEdgeMass, h, if_true] using continuous_factorEdgeMass p (tangentSlot p q)
  · simp only [spectralEdgeMass, h, if_false]
    exact continuous_const

theorem continuous_logSpectralObjective : Continuous logSpectralObjective := by
  unfold logSpectralObjective
  apply continuous_finsetSum _
  intro p _
  unfold logFactor weightedEntropy
  apply Continuous.add
  · apply continuous_finsetSum _
    intro s _
    simp only [mul_sub]
    have h : Continuous fun d : SpectralArray => d p s := continuous_apply_apply p s
    exact (h.mul continuous_const).sub (Real.continuous_mul_log.comp h)
  · apply continuous_const.mul
    exact continuous_finsetSum _ fun i _ =>
      Real.continuous_mul_log.comp (continuous_factorEdgeMass p i)

theorem isClosed_spectralArrays (n : Overlap) : IsClosed {d : SpectralArray | IsSpectralArray d n} := by
  have he : {d : SpectralArray | IsSpectralArray d n} =
      (⋂ p, ⋂ s, {d : SpectralArray | 0 ≤ d p s}) ∩
      (⋂ p, {d : SpectralArray | ∑ s, d p s = n p}) ∩
      (⋂ p, ⋂ q, {d : SpectralArray | spectralEdgeMass d p q = spectralEdgeMass d q p}) := by
    ext d
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonnegative, h.overlap_sum⟩, h.edge_symmetric⟩,
      fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [he]
  refine ((isClosed_iInter fun p => isClosed_iInter fun s =>
    isClosed_le continuous_const (continuous_apply_apply p s)).inter ?_).inter ?_
  · exact isClosed_iInter fun p =>
      isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply_apply p s) continuous_const
  · exact isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_eq (continuous_spectralEdgeMass p q) (continuous_spectralEdgeMass q p)

theorem isCompact_spectralArrays (n : Overlap) :
    IsCompact {d : SpectralArray | IsSpectralArray d n} := by
  refine (isCompact_Icc (a := (0 : SpectralArray)) (b := fun p _ => n p)).of_isClosed_subset
    (isClosed_spectralArrays n) ?_
  intro d hd
  refine ⟨hd.nonnegative, fun p s => ?_⟩
  calc
    d p s ≤ ∑ t, d p t := single_le_sum (fun t _ => hd.nonnegative p t) (mem_univ s)
    _ = n p := hd.overlap_sum p

/-- The feasible spectral objective attains its maximum at every overlap. -/
theorem isOverlap_has_maximizing_spectralArray {n : Overlap} (hn : IsOverlap n) :
    ∃ d : SpectralArray, IsSpectralArray d n ∧
      ∀ e : SpectralArray, IsSpectralArray e n → logSpectralObjective e ≤ logSpectralObjective d :=
  (isCompact_spectralArrays n).exists_isMaxOn (isOverlap_has_spectralArray hn)
    continuous_logSpectralObjective.continuousOn

end QEDE060
