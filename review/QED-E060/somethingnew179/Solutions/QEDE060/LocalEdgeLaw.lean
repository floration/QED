import Solutions.QEDE060.LocalEdgeEncoding
import Solutions.QEDE060.LocalFactorEnvelope
import Solutions.QEDE060.LocalSpectrumLaw

/-!
# A spectral array with prescribed nearby edge masses

Each colour pair reads a row of four incidences from the undirected edge
vector. Its centered means determine an affine tilt of the local spectrum law.
-/

open Finset

namespace QEDE060

open LocalPeakGeometry LocalSpectrumLaw UniformHessian

private def spectrumAtIndex (s : SpectrumIndex) : FactorSpectrum :=
  ⟨SpectrumData.spectra.get s, List.mem_toFinset.mpr (List.get_mem _ _)⟩

private theorem spectrumAtIndex_bijective : Function.Bijective spectrumAtIndex := by
  have h : SpectrumData.spectra.Nodup := by decide +kernel
  refine ⟨fun _ _ hp => h.injective_get (congrArg Subtype.val hp), ?_⟩
  intro s
  obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_toFinset.mp s.property)
  exact ⟨i, Subtype.ext hi⟩

/-- The two finite enumerations index the same local spectra. -/
noncomputable def spectrumIndexEquiv : SpectrumIndex ≃ FactorSpectrum :=
  Equiv.ofBijective spectrumAtIndex spectrumAtIndex_bijective

theorem uniformLaw_eq_probability (s : SpectrumIndex) :
    uniformLaw s = uniformSpectrumProbability (spectrumIndexEquiv s) := by
  change (((SpectrumData.weight (SpectrumData.spectra.get s) : ℚ) / 900 : ℚ) : ℝ) =
    (SpectrumData.weight (SpectrumData.spectra.get s) : ℝ) / 900
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

theorem centeredSpectrum_eq_count (s : SpectrumIndex) (i : Fin 4) :
    centeredSpectrum s i = (spectrumCount (spectrumIndexEquiv s) i : ℝ) - 5 / 4 := by
  change (((SpectrumData.coord i (SpectrumData.spectra.get s) : ℚ) - 5 / 4 : ℚ) : ℝ) =
    (SpectrumData.coord i (SpectrumData.spectra.get s) : ℝ) - 5 / 4
  simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

/-- Read the four incident edge masses at each colour pair. -/
noncomputable def rowsOfEdges : EdgeVector →ₗ[ℝ] FactorRows where
  toFun m p i := m (incident (encodeColourPair p) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rowsOfEdges_apply (m : EdgeVector) (p : ColourPair) (i : Fin 4) :
    rowsOfEdges m p i = m (incident (encodeColourPair p) i) := rfl

theorem rowsOfEdges_edgeVector {d : SpectralArray} {n : Overlap}
    (hd : IsSpectralArray d n) : rowsOfEdges (edgeVector d) = spectralFactorRows d := by
  funext p i
  exact edgeVector_incident hd p i

theorem rowsOfEdges_sum (m : EdgeVector) (p : ColourPair) :
    (∑ i, rowsOfEdges m p i) = 5 * degreeChange m (encodeColourPair p) := by
  simp only [rowsOfEdges_apply, degreeChange]
  ring

/-- The four conditional means, centered at the uniform law. -/
noncomputable def edgeMeanDeviation (n : Overlap) (m : EdgeVector) (p : ColourPair) : RowVector :=
  fun i => rowsOfEdges m p i / n p - 5 / 4

theorem edgeMeanDeviation_sum {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (p : ColourPair) : ∑ i, edgeMeanDeviation n m p i = 0 := by
  simp only [edgeMeanDeviation, sum_sub_distrib, ← sum_div, rowsOfEdges_sum, hdegree,
    decode_encode_colourPair, mul_div_cancel_right₀ _ (hn p).ne']
  norm_num [sum_const, nsmul_eq_mul]

theorem edgeMeanDeviation_eq_rowDeviation {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (p : ColourPair) (i : Fin 4) :
    edgeMeanDeviation n m p i = rowDeviation (m - uniformEdges) (encodeColourPair p) i / n p := by
  have hd : degreeChange (m - uniformEdges) (encodeColourPair p) = n p - 1 / 9 := by
    calc
      _ = degreeChange m (encodeColourPair p) - degreeChange uniformEdges (encodeColourPair p) := by
        simp only [degreeChange, Pi.sub_apply, sum_sub_distrib, sub_div]
      _ = _ := by rw [hdegree, decode_encode_colourPair, degreeChange_uniformEdges]
  simp only [edgeMeanDeviation, rowsOfEdges_apply, rowDeviation, hd, Pi.sub_apply, uniformEdges]
  field_simp [(hn p).ne']
  ring

/-- Use the affine spectrum law independently at each vertex. -/
noncomputable def affineSpectralArray (n : Overlap) (m : EdgeVector) : SpectralArray :=
  fun p s => n p * affineLaw (edgeMeanDeviation n m p) (spectrumIndexEquiv.symm s)

theorem affineSpectralArray_overlap_sum (n : Overlap) (m : EdgeVector) (p : ColourPair) :
    ∑ s, affineSpectralArray n m p s = n p := by
  change (∑ s : FactorSpectrum, n p *
    affineLaw (edgeMeanDeviation n m p) (spectrumIndexEquiv.symm s)) = n p
  rw [← mul_sum, ← spectrumIndexEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, affineLaw_sum, mul_one]

theorem affineSpectralArray_factorEdgeMass {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (p : ColourPair) (i : Fin 4) :
    factorEdgeMass (affineSpectralArray n m p) i = rowsOfEdges m p i := by
  let δ := edgeMeanDeviation n m p
  have hc (s : SpectrumIndex) :
      (spectrumCount (spectrumIndexEquiv s) i : ℝ) = centeredSpectrum s i + 5 / 4 := by
    rw [centeredSpectrum_eq_count, sub_add_cancel]
  have hMean : (∑ s : FactorSpectrum, affineLaw δ (spectrumIndexEquiv.symm s) *
      (spectrumCount s i : ℝ)) = δ i + 5 / 4 := by
    rw [← spectrumIndexEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, hc, mul_add, sum_add_distrib, ← sum_mul,
      affineLaw_sum, one_mul, affineLaw_mean δ (edgeMeanDeviation_sum hn hdegree p)]
  change factorEdgeMass (fun s => n p * affineLaw δ (spectrumIndexEquiv.symm s)) i = _
  rw [factorEdgeMass_scale, factorEdgeMass, hMean]
  change n p * (rowsOfEdges m p i / n p - 5 / 4 + 5 / 4) = _
  rw [sub_add_cancel, mul_div_cancel₀ _ (hn p).ne']

theorem affineSpectralArray_rows {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v)) :
    spectralFactorRows (affineSpectralArray n m) = rowsOfEdges m := by
  funext p i
  exact affineSpectralArray_factorEdgeMass hn hdegree p i

private theorem incident_slot_symm :
    ∀ p q, tangentAdjacent p q →
      incident (encodeColourPair p) (tangentSlot p q) =
        incident (encodeColourPair q) (tangentSlot q p) := by
  decide +kernel

private theorem incident_slot_of_edge :
    ∀ e,
      let p := decodeColourPair (edge e).1
      let q := decodeColourPair (edge e).2
      tangentAdjacent p q ∧ incident (encodeColourPair p) (tangentSlot p q) = e := by
  decide +kernel

/-- The vertexwise affine laws are compatible across every edge. -/
theorem affineSpectralArray_feasible {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hδ : ∀ p i, |edgeMeanDeviation n m p i| ≤ (1 / 2500 : ℝ)) :
    IsSpectralArray (affineSpectralArray n m) n := by
  refine ⟨fun p s => ?_, affineSpectralArray_overlap_sum n m, fun p q => ?_⟩
  · exact (mul_pos (hn p) (affineLaw_pos (edgeMeanDeviation n m p) (hδ p) _)).le
  · have hs : tangentAdjacent p q ↔ tangentAdjacent q p := by
      simp [tangentAdjacent, ne_comm]
    by_cases h : tangentAdjacent p q
    · have h' := hs.mp h
      simp only [spectralEdgeMass, h, h', if_true,
        affineSpectralArray_factorEdgeMass hn hdegree, rowsOfEdges_apply, incident_slot_symm p q h]
    · simp [spectralEdgeMass, h, hs.not.mp h]

theorem edgeVector_affineSpectralArray {n : Overlap} {m : EdgeVector}
    (hn : ∀ p, 0 < n p) (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v)) :
    edgeVector (affineSpectralArray n m) = m := by
  funext e
  obtain ⟨hadj, he⟩ := incident_slot_of_edge e
  simp only [edgeVector, spectralEdgeMass, hadj, if_true,
    affineSpectralArray_factorEdgeMass hn hdegree, rowsOfEdges_apply, he]

end QEDE060
