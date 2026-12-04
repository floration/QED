import Solutions.QEDE060.HistogramObjective
import Solutions.QEDE060.SpectralHessian
import Solutions.QEDE060.SpectralLatticeReal

/-!
# Identifying spectral histograms with the constraint lattice
-/

open Finset
open QEDE060.UniformHessian QEDE060.DoubleRainbow

namespace QEDE060.SpectralLattice

noncomputable def columnLabel : Column ≃ JointLabel :=
  labelEquiv.symm.trans (colourPairEquiv.symm.prodCongr
    ((finCongr (show 36 = SpectrumData.spectra.length by decide)).trans spectrumIndexEquiv))

theorem columnLabel_colour (c : Column) : (columnLabel c).1 = decodeColourPair (vertex c) := rfl

theorem columnLabel_spectrum (c : Column) : (columnLabel c).2.val = spectrum c := rfl

noncomputable def unflatten (x : Column → ℝ) : SpectralArray :=
  fun p s => x (columnLabel.symm (p, s))

noncomputable def flatten (d : SpectralArray) : Column → ℝ :=
  fun c => d (columnLabel c).1 (columnLabel c).2

theorem unflatten_flatten (d : SpectralArray) : unflatten (flatten d) = d := by
  funext p s
  simp [unflatten, flatten]

theorem flatten_unflatten (x : Column → ℝ) : flatten (unflatten x) = x := by
  funext c
  simp [unflatten, flatten]

theorem sum_columns (x : Column → ℝ) (f : JointLabel → ℝ) :
    (∑ c, f (columnLabel c) * x c) = ∑ l, f l * unflatten x l.1 l.2 := by
  simpa only [unflatten, Prod.eta, Equiv.symm_apply_apply] using
    columnLabel.sum_comp (fun l : JointLabel => f l * unflatten x l.1 l.2)

theorem leftCoefficient_as_indicator (i : Fin 3) (c : Column) :
    (leftCoefficient i c : ℝ) = if (columnLabel c).1.1 = i then 1 else 0 := by
  rw [columnLabel_colour]
  have he : (vertex c).val / 3 = i.val ↔ (decodeColourPair (vertex c)).1 = i := by
    constructor
    · intro h
      apply Fin.ext
      exact h
    · intro h
      exact congrArg Fin.val h
  unfold leftCoefficient
  split_ifs with h
  · norm_num
  · exact False.elim (‹(decodeColourPair (vertex c)).1 ≠ i› (he.mp h))
  · exact False.elim (h (he.mpr ‹(decodeColourPair (vertex c)).1 = i›))
  · norm_num

theorem rightCoefficient_as_indicator (j : Fin 3) (c : Column) :
    (rightCoefficient j c : ℝ) = if (columnLabel c).1.2 = j then 1 else 0 := by
  rw [columnLabel_colour]
  have he : (vertex c).val % 3 = j.val ↔ (decodeColourPair (vertex c)).2 = j := by
    constructor
    · intro h
      apply Fin.ext
      exact h
    · intro h
      exact congrArg Fin.val h
  unfold rightCoefficient
  split_ifs with h
  · norm_num
  · exact False.elim (‹(decodeColourPair (vertex c)).2 ≠ j› (he.mp h))
  · exact False.elim (h (he.mpr ‹(decodeColourPair (vertex c)).2 = j›))
  · norm_num

theorem realLeftMass_eq_rows (x : Column → ℝ) (i : Fin 3) :
    realLeftMass x i = ∑ j : Fin 3, ∑ s, unflatten x (i, j) s := by
  unfold realLeftMass
  simp_rw [leftCoefficient_as_indicator]
  rw [sum_columns x (fun l => if l.1.1 = i then 1 else 0), Fintype.sum_prod_type]
  have h (p : ColourPair) : (∑ s, (if p.1 = i then 1 else 0 : ℝ) * unflatten x p s) =
      if p.1 = i then ∑ s, unflatten x p s else 0 := by
    by_cases hp : p.1 = i <;> simp [hp]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  have h' (a : Fin 3) : (∑ j : Fin 3, if a = i then ∑ s, unflatten x (a, j) s else 0) =
      if a = i then ∑ j : Fin 3, ∑ s, unflatten x (a, j) s else 0 := by
    by_cases ha : a = i <;> simp [ha]
  simp_rw [h', sum_ite_eq', mem_univ, if_true]

theorem realRightMass_eq_columns (x : Column → ℝ) (j : Fin 3) :
    realRightMass x j = ∑ i : Fin 3, ∑ s, unflatten x (i, j) s := by
  unfold realRightMass
  simp_rw [rightCoefficient_as_indicator]
  rw [sum_columns x (fun l => if l.1.2 = j then 1 else 0), Fintype.sum_prod_type]
  have h (p : ColourPair) : (∑ s, (if p.2 = j then 1 else 0 : ℝ) * unflatten x p s) =
      if p.2 = j then ∑ s, unflatten x p s else 0 := by
    by_cases hp : p.2 = j <;> simp [hp]
  simp_rw [h]
  rw [Fintype.sum_prod_type, sum_comm]
  have h' (b : Fin 3) : (∑ i : Fin 3, if b = j then ∑ s, unflatten x (i, b) s else 0) =
      if b = j then ∑ i : Fin 3, ∑ s, unflatten x (i, b) s else 0 := by
    by_cases hb : b = j <;> simp [hb]
  simp_rw [h', sum_ite_eq', mem_univ, if_true]

def edgeColourPair (e : Fin 18) : ColourPair × ColourPair :=
  (decodeColourPair (edge e).1, decodeColourPair (edge e).2)

theorem edgeColourPair_adjacent : ∀ e : Fin 18,
    tangentAdjacent (edgeColourPair e).1 (edgeColourPair e).2 := by decide

theorem edgeColourPair_ordered : ∀ e : Fin 18,
    tangentColourIndex (edgeColourPair e).1 < tangentColourIndex (edgeColourPair e).2 := by decide

theorem edgeColourPair_injective : Function.Injective edgeColourPair := by decide

theorem edgeColourPair_covers : ∀ p q : ColourPair, tangentAdjacent p q →
    ∃ e : Fin 18, edgeColourPair e = (p, q) ∨ edgeColourPair e = (q, p) := by decide

theorem sum_matchingMass_eq_edges {m : ℕ} (h : JointHistogram m) {f : ℕ → ℝ} (hzero : f 0 = 0) :
    (∑ k : EdgeColours, f (histogramMatchingMass h k)) =
      ∑ e, f (histogramEdgeMass h (edgeColourPair e).1 (edgeColourPair e).2) := by
  let e : Fin 18 ↪ EdgeColours := ⟨edgeColourPair, edgeColourPair_injective⟩
  calc
    _ = ∑ k ∈ univ.map e, f (histogramMatchingMass h k) := by
      symm
      apply sum_subset (subset_univ _)
      rintro ⟨p, q⟩ _ hnot
      by_cases hlt : tangentColourIndex p < tangentColourIndex q
      · have hno : ¬ tangentAdjacent p q := by
          intro ha
          obtain ⟨j, hj | hj⟩ := edgeColourPair_covers p q ha
          · exact hnot (mem_map.mpr ⟨j, mem_univ _, hj⟩)
          · have hjlt := edgeColourPair_ordered j
            rw [hj] at hjlt
            exact (not_lt_of_gt hlt) hjlt
        simp [histogramMatchingMass, histogramEdgeMass, hlt, hno, hzero]
      · simp [histogramMatchingMass, hlt, hzero]
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro j _
      exact congrArg f (if_pos (edgeColourPair_ordered j))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem reciprocalCoefficient_eq : ∀ (e : Fin 18) (c : Column),
    let p := (edgeColourPair e).1
    let q := (edgeColourPair e).2
    let r := decodeColourPair (vertex c)
    reciprocalCoefficient e c =
      (if r = p then (SpectrumData.coord (tangentSlot p q) (spectrum c) : ℤ) else 0) -
        (if r = q then (SpectrumData.coord (tangentSlot q p) (spectrum c) : ℤ) else 0) := by
  decide +kernel

private theorem sum_columns_incident (x : Column → ℝ) (p : ColourPair) (i : Fin 4) :
    (∑ c, (if (columnLabel c).1 = p then (spectrumCount (columnLabel c).2 i : ℝ) else 0) * x c) =
      factorEdgeMass (unflatten x p) i := by
  rw [sum_columns x (fun l => if l.1 = p then (spectrumCount l.2 i : ℝ) else 0), Fintype.sum_prod_type]
  have hh (r : ColourPair) : (∑ s, (if r = p then (spectrumCount s i : ℝ) else 0) * unflatten x r s) =
      if r = p then factorEdgeMass (unflatten x r) i else 0 := by
    by_cases hr : r = p <;> simp [hr, factorEdgeMass, mul_comm]
  simp_rw [hh, sum_ite_eq', mem_univ, if_true]

theorem realReciprocalMass_eq_edge_difference (x : Column → ℝ) (e : Fin 18) :
    let p := (edgeColourPair e).1
    let q := (edgeColourPair e).2
    realReciprocalMass x e = spectralEdgeMass (unflatten x) p q - spectralEdgeMass (unflatten x) q p := by
  let p := (edgeColourPair e).1
  let q := (edgeColourPair e).2
  have hpq : tangentAdjacent p q := edgeColourPair_adjacent e
  have hqp : tangentAdjacent q p := ⟨hpq.1.symm, hpq.2.symm⟩
  have hcoef (c : Column) : (reciprocalCoefficient e c : ℝ) =
      (if (columnLabel c).1 = p then (spectrumCount (columnLabel c).2 (tangentSlot p q) : ℝ) else 0) -
        (if (columnLabel c).1 = q then (spectrumCount (columnLabel c).2 (tangentSlot q p) : ℝ) else 0) := by
    rw [reciprocalCoefficient_eq]
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero, columnLabel_colour,
      spectrumCount, columnLabel_spectrum, p, q]
    split_ifs <;> simp_all
  change realReciprocalMass x e = spectralEdgeMass (unflatten x) p q - spectralEdgeMass (unflatten x) q p
  simp only [realReciprocalMass, hcoef, sub_mul, sum_sub_distrib, sum_columns_incident,
    spectralEdgeMass, if_pos hpq, if_pos hqp]

theorem realReciprocalMass_zero_iff (x : Column → ℝ) : (∀ e, realReciprocalMass x e = 0) ↔
    ∀ p q, spectralEdgeMass (unflatten x) p q = spectralEdgeMass (unflatten x) q p := by
  constructor
  · intro h p q
    by_cases hpq : tangentAdjacent p q
    · obtain ⟨e, he | he⟩ := edgeColourPair_covers p q hpq
      · have heq := realReciprocalMass_eq_edge_difference x e
        dsimp only at heq
        rw [he, h e] at heq
        exact sub_eq_zero.mp heq.symm
      · have heq := realReciprocalMass_eq_edge_difference x e
        dsimp only at heq
        rw [he, h e] at heq
        exact (sub_eq_zero.mp heq.symm).symm
    · have hqp : ¬ tangentAdjacent q p := fun h => hpq ⟨h.1.symm, h.2.symm⟩
      simp [spectralEdgeMass, hpq, hqp]
  · intro h e
    rw [realReciprocalMass_eq_edge_difference, h, sub_self]

theorem isSpectralTangent_unflatten {x : Column → ℝ} (h : RealRawConstraints 0 x) :
    IsSpectralTangent (unflatten x) := by
  refine ⟨(realReciprocalMass_zero_iff x).mp h.2.2, ?_⟩
  apply zeroMargins_of_row_column (fun p => ∑ s, unflatten x p s)
  · intro i
    rw [← realLeftMass_eq_rows x i, h.1 i, mul_zero]
  · intro j
    rw [← realRightMass_eq_columns x j, h.2.1 j, mul_zero]

theorem realRawConstraints_flatten {d : SpectralArray} {n : Overlap} (hn : IsOverlap n)
    (hd : IsSpectralArray d n) : RealRawConstraints (1 / 6) (flatten d) := by
  refine ⟨?_, ?_, (realReciprocalMass_zero_iff (flatten d)).mpr ?_⟩
  · intro i
    rw [realLeftMass_eq_rows, unflatten_flatten]
    simp only [hd.overlap_sum, hn.2.1]
    norm_num
  · intro j
    rw [realRightMass_eq_columns, unflatten_flatten]
    simp only [hd.overlap_sum, hn.2.2]
    norm_num
  · rw [unflatten_flatten]
    exact hd.edge_symmetric

theorem uniformOverlap_isOverlap : IsOverlap uniformOverlap := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ <;> norm_num [uniformOverlap, sum_const, nsmul_eq_mul]

theorem uniform_rawConstraints : RealRawConstraints (1 / 6) (flatten uniformSpectralArray) :=
  realRawConstraints_flatten uniformOverlap_isOverlap uniformSpectralArray_feasible

noncomputable def unflattenLinear : (Column → ℝ) →ₗ[ℝ] SpectralArray where
  toFun := unflatten
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def spectralDirection : (Fin 301 → ℝ) →ₗ[ℝ] SpectralArray :=
  unflattenLinear.comp ((TangentSpace ℝ).subtype.comp (freeLinearEquiv ℝ).toLinearMap)

theorem spectralDirection_isTangent (y : Fin 301 → ℝ) : IsSpectralTangent (spectralDirection y) :=
  isSpectralTangent_unflatten ((tangent_iff_original _).mp ((freeLinearEquiv ℝ) y).property)

theorem spectralDirection_injective : Function.Injective spectralDirection := by
  intro y z h
  apply (freeLinearEquiv ℝ).injective
  apply Subtype.ext
  have h' := congrArg flatten h
  change flatten (unflatten ((freeLinearEquiv ℝ y).val)) = flatten (unflatten ((freeLinearEquiv ℝ z).val)) at h'
  simpa only [flatten_unflatten] using h'

noncomputable def uniformFree : Fin 301 → ℝ := flatten uniformSpectralArray ∘ freeColumn

theorem densityCoordinates_shift (y : Fin 301 → ℝ) :
    unflatten (densityCoordinates (uniformFree + y)).val = uniformSpectralArray + spectralDirection y := by
  let x : Column → ℝ := flatten uniformSpectralArray + (freeLinearEquiv ℝ y).val
  have hx : Matrix.mulVec (castMatrix ℝ reducedMatrix) x = targetOver (1 / 6 : ℝ) := by
    change reducedLinear ℝ x = _
    unfold x
    rw [map_add, show reducedLinear ℝ ((freeLinearEquiv ℝ y).val) = 0 from (freeLinearEquiv ℝ y).property, add_zero]
    exact (real_reduced_iff_raw _ _).mpr uniform_rawConstraints
  have hfree : x ∘ freeColumn = uniformFree + y := by
    funext j
    have h := congrFun ((freeLinearEquiv ℝ).symm_apply_apply y) j
    change (freeLinearEquiv ℝ y).val (freeColumn j) = y j at h
    exact congrArg (fun z => uniformFree j + z) h
  have he : (densityCoordinates (uniformFree + y)).val = x := by
    change completeOver (targetOver (1 / 6 : ℝ)) (uniformFree + y) = x
    rw [← hfree]
    exact completeOver_unique hx
  rw [he]
  change unflattenLinear x = _
  have hbase : unflattenLinear (flatten uniformSpectralArray) = uniformSpectralArray := by
    change unflatten (flatten uniformSpectralArray) = _
    exact unflatten_flatten _
  simp only [x, map_add, hbase, spectralDirection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.subtype_apply]

end QEDE060.SpectralLattice
