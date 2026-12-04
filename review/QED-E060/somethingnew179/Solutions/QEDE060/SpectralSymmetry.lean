import Solutions.QEDE060.OverlapObjective

/-!
# Colour symmetry of feasible spectral arrays

Each colour action permutes the four local slots by a symmetry of the
two-by-two rectangle. Reindexing spectra by this permutation preserves their
weights and transports the edge constraints.
-/

open Finset

namespace QEDE060

private noncomputable def ColourAction.equiv (a : ColourAction) : ColourPair ≃ ColourPair :=
  let e := (colourPermutation a.row).prodCongr (colourPermutation a.column)
  if a.transpose then (Equiv.prodComm _ _).trans e else e

private theorem ColourAction.equiv_apply (a : ColourAction) (p : ColourPair) :
    a.equiv p = a.apply p := by
  obtain ⟨i, j⟩ := p
  cases h : a.transpose <;>
    simp [ColourAction.equiv, ColourAction.apply, h, colourPermutation, Prod.map]

private theorem ColourAction.adjacent_apply_iff (a : ColourAction) (p q : ColourPair) :
    tangentAdjacent (a.apply p) (a.apply q) ↔ tangentAdjacent p q := by
  have h (k : Fin 6) (i j : Fin 3) : permutationTable k i ≠ permutationTable k j ↔ i ≠ j :=
    (colourPermutation k).injective.ne_iff
  cases ht : a.transpose <;> simp [ColourAction.apply, ht, tangentAdjacent, h, and_comm]

/-- The four row and column reversals, with and without transposition. -/
private def rectangleSlot (k : Fin 8) (i : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0],
    ![0, 2, 1, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 1, 2, 0]] k i

private theorem rectangleSlot_bijective : ∀ k, Function.Bijective (rectangleSlot k) := by decide

private noncomputable def rectangleSlotEquiv (k : Fin 8) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (rectangleSlot k) (rectangleSlot_bijective k)

private def ColourAction.pattern (a : ColourAction) (p : ColourPair) : Fin 8 :=
  let base := tangentSlot (a.apply p) (a.apply (tangentNeighbour p 0))
  ⟨base.val + if a.transpose then 4 else 0, by split <;> omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem rectangleSlot_matches :
    ∀ (r c : Fin 6) (t : Bool) (p : ColourPair) (i : Fin 4),
      let a : ColourAction := ⟨r, c, t⟩
      rectangleSlot (a.pattern p) i =
        tangentSlot (a.apply p) (a.apply (tangentNeighbour p i)) := by decide

private theorem ColourAction.neighbour_apply (a : ColourAction) (p : ColourPair) (i : Fin 4) :
    a.apply (tangentNeighbour p i) =
      tangentNeighbour (a.apply p) (rectangleSlot (a.pattern p) i) := by
  obtain ⟨r, c, t⟩ := a
  rw [rectangleSlot_matches r c t p i]
  exact (tangentNeighbour_slot _ _
    ((ColourAction.adjacent_apply_iff _ _ _).mpr (tangentNeighbour_adjacent p i))).symm

private def rectangleSpectrumData (k : Fin 8) (s : FactorSpectrum) : SpectrumData.Spectrum :=
  (spectrumCount s (rectangleSlot k 0), spectrumCount s (rectangleSlot k 1),
    spectrumCount s (rectangleSlot k 2), spectrumCount s (rectangleSlot k 3))

private theorem rectangleSpectrum_mem :
    ∀ (k : Fin 8) (s : FactorSpectrum), rectangleSpectrumData k s ∈ spectrumSet := by decide

private def rectangleSpectrum (k : Fin 8) (s : FactorSpectrum) : FactorSpectrum :=
  ⟨rectangleSpectrumData k s, rectangleSpectrum_mem k s⟩

private theorem rectangleSpectrum_count (k : Fin 8) (s : FactorSpectrum) (i : Fin 4) :
    spectrumCount (rectangleSpectrum k s) i = spectrumCount s (rectangleSlot k i) := by
  fin_cases i <;> rfl

private theorem spectrumCount_injective :
    Function.Injective (spectrumCount : FactorSpectrum → Fin 4 → ℕ) := by
  intro s t h
  apply Subtype.ext
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

private theorem rectangleSpectrum_bijective (k : Fin 8) :
    Function.Bijective (rectangleSpectrum k) := by
  apply Finite.injective_iff_bijective.mp
  intro s t h
  apply spectrumCount_injective
  funext i
  obtain ⟨j, hj⟩ := (rectangleSlotEquiv k).surjective i
  change rectangleSlot k j = i at hj
  rw [← hj, ← rectangleSpectrum_count, ← rectangleSpectrum_count, h]

private noncomputable def rectangleSpectrumEquiv (k : Fin 8) : FactorSpectrum ≃ FactorSpectrum :=
  Equiv.ofBijective (rectangleSpectrum k) (rectangleSpectrum_bijective k)

private theorem rectangleSpectrum_weight (k : Fin 8) (s : FactorSpectrum) :
    factorSpectrumWeight (rectangleSpectrum k s) = factorSpectrumWeight s := by
  have h : ∀ (k : Fin 8) (s : FactorSpectrum),
      spectrumWeight (rectangleSpectrum k s) = spectrumWeight s := by decide
  exact congrArg (fun n : ℕ => (n : ℝ)) (h k s)

private theorem factorEdgeMass_rectangle (k : Fin 8) (d : FactorSpectrum → ℝ) (i : Fin 4) :
    factorEdgeMass (d ∘ rectangleSpectrum k) (rectangleSlot k i) = factorEdgeMass d i := by
  simpa only [factorEdgeMass, Function.comp_apply, Equiv.ofBijective_apply,
    rectangleSpectrum_count, rectangleSpectrumEquiv] using
    (rectangleSpectrumEquiv k).sum_comp (fun s => d s * (spectrumCount s i : ℝ))

private theorem logFactor_rectangle (k : Fin 8) (d : FactorSpectrum → ℝ) :
    logFactor (d ∘ rectangleSpectrum k) = logFactor d := by
  have hEntropy : weightedEntropy (d ∘ rectangleSpectrum k) factorSpectrumWeight =
      weightedEntropy d factorSpectrumWeight := by
    simpa only [weightedEntropy, Function.comp_apply, rectangleSpectrumEquiv,
      Equiv.ofBijective_apply, rectangleSpectrum_weight] using
      (rectangleSpectrumEquiv k).sum_comp
        (fun s => d s * (Real.log (factorSpectrumWeight s) - Real.log (d s)))
  rw [logFactor, logFactor, hEntropy]
  congr 2
  rw [← (rectangleSlotEquiv k).sum_comp
    (fun i => factorEdgeMass (d ∘ rectangleSpectrum k) i *
      Real.log (factorEdgeMass (d ∘ rectangleSpectrum k) i))]
  simp only [rectangleSlotEquiv, Equiv.ofBijective_apply, factorEdgeMass_rectangle]

/-- Move the array at the reindexed overlap to the original coordinates. -/
noncomputable def ColourAction.transportSpectralArray (a : ColourAction) (d : SpectralArray) :
    SpectralArray := fun p s =>
  let q := a.equiv.symm p
  d q (rectangleSpectrum (a.pattern q) s)

private theorem ColourAction.transportSpectralArray_apply (a : ColourAction) (d : SpectralArray)
    (p : ColourPair) :
    a.transportSpectralArray d (a.apply p) = d p ∘ rectangleSpectrum (a.pattern p) := by
  have h : a.equiv.symm (a.apply p) = p :=
    (congrArg a.equiv.symm (a.equiv_apply p).symm).trans (a.equiv.symm_apply_apply p)
  funext s
  change d (a.equiv.symm (a.apply p)) (rectangleSpectrum (a.pattern (a.equiv.symm (a.apply p))) s) =
    d p (rectangleSpectrum (a.pattern p) s)
  rw [h]

private theorem ColourAction.spectralEdgeMass_transport (a : ColourAction) (d : SpectralArray)
    (p q : ColourPair) :
    spectralEdgeMass (a.transportSpectralArray d) (a.apply p) (a.apply q) =
      spectralEdgeMass d p q := by
  by_cases h : tangentAdjacent p q
  · obtain ⟨i, rfl⟩ : ∃ i, tangentNeighbour p i = q :=
      ⟨tangentSlot p q, tangentNeighbour_slot p q h⟩
    rw [a.neighbour_apply, spectralEdgeMass_neighbour, spectralEdgeMass_neighbour,
      a.transportSpectralArray_apply, factorEdgeMass_rectangle]
  · simp [spectralEdgeMass, h, a.adjacent_apply_iff]

theorem ColourAction.transportSpectralArray_feasible (a : ColourAction)
    {d : SpectralArray} {y : Overlap} (hd : IsSpectralArray d (y ∘ a.apply)) :
    IsSpectralArray (a.transportSpectralArray d) y := by
  refine ⟨fun p s => hd.nonnegative _ _, ?_, ?_⟩
  · intro p
    obtain ⟨q, rfl⟩ := a.equiv.surjective p
    rw [a.equiv_apply, a.transportSpectralArray_apply]
    exact ((rectangleSpectrumEquiv (a.pattern q)).sum_comp (d q)).trans (hd.overlap_sum q)
  · intro p q
    obtain ⟨p', rfl⟩ := a.equiv.surjective p
    obtain ⟨q', rfl⟩ := a.equiv.surjective q
    simp only [a.equiv_apply, a.spectralEdgeMass_transport]
    exact hd.edge_symmetric p' q'

theorem ColourAction.logSpectralObjective_transport (a : ColourAction) (d : SpectralArray) :
    logSpectralObjective (a.transportSpectralArray d) = logSpectralObjective d := by
  unfold logSpectralObjective
  rw [← a.equiv.sum_comp (fun p => logFactor (a.transportSpectralArray d p))]
  simp only [a.equiv_apply, a.transportSpectralArray_apply, logFactor_rectangle]

end QEDE060
