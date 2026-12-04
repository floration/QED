import Solutions.QEDE060.LocalPeakGeometry
import Solutions.QEDE060.OverlapObjective

/-!
# Coordinates for the local edge estimate

The local Hessian certificate indexes vertices by integers in row-major
order. The overlap objective uses pairs of colours and oriented edge masses.
-/

open Finset

namespace QEDE060

open LocalPeakGeometry UniformHessian

def encodeColourPair (p : ColourPair) : Fin 9 :=
  ⟨tangentColourIndex p, by unfold tangentColourIndex; omega⟩

def decodeColourPair (v : Fin 9) : ColourPair :=
  (⟨v.val / 3, by omega⟩, ⟨v.val % 3, by omega⟩)

@[simp] theorem decode_encode_colourPair :
    ∀ p, decodeColourPair (encodeColourPair p) = p := by decide +kernel

@[simp] theorem encode_decode_colourPair :
    ∀ v, encodeColourPair (decodeColourPair v) = v := by decide +kernel

def colourPairEquiv : ColourPair ≃ Fin 9 :=
  ⟨encodeColourPair, decodeColourPair, decode_encode_colourPair, encode_decode_colourPair⟩

private theorem incident_endpoints :
    ∀ (p : ColourPair) (i : Fin 4),
      let v := encodeColourPair p
      let w := encodeColourPair (tangentNeighbour p i)
      edge (incident v i) = (v, w) ∨ edge (incident v i) = (w, v) := by
  decide +kernel

private theorem decoded_edge_adjacent :
    ∀ e, tangentAdjacent (decodeColourPair (edge e).1) (decodeColourPair (edge e).2) := by
  decide +kernel

/-- Take one orientation of each allowed edge. Feasibility identifies the two orientations. -/
noncomputable def edgeVector (d : SpectralArray) : EdgeVector :=
  fun e => spectralEdgeMass d (decodeColourPair (edge e).1) (decodeColourPair (edge e).2)

theorem edgeVector_incident_of_symmetric {d : SpectralArray}
    (hd : ∀ p q, spectralEdgeMass d p q = spectralEdgeMass d q p)
    (p : ColourPair) (i : Fin 4) :
    edgeVector d (incident (encodeColourPair p) i) = factorEdgeMass (d p) i := by
  unfold edgeVector
  rcases incident_endpoints p i with h | h
  · rw [h]
    simpa only [decode_encode_colourPair] using spectralEdgeMass_neighbour d p i
  · rw [h]
    simp only [decode_encode_colourPair]
    exact (hd (tangentNeighbour p i) p).trans (spectralEdgeMass_neighbour d p i)

theorem edgeVector_incident {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (p : ColourPair) (i : Fin 4) :
    edgeVector d (incident (encodeColourPair p) i) = factorEdgeMass (d p) i :=
  edgeVector_incident_of_symmetric hd.edge_symmetric p i

theorem edgeVector_incident_decode {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (v : Fin 9) (i : Fin 4) :
    edgeVector d (incident v i) = factorEdgeMass (d (decodeColourPair v)) i := by
  simpa only [encode_decode_colourPair] using edgeVector_incident hd (decodeColourPair v) i

theorem edgeVector_nonneg {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (e : Fin 18) : 0 ≤ edgeVector d e := spectralEdgeMass_nonneg hd _ _

theorem edgeVector_degree {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (v : Fin 9) : degreeChange (edgeVector d) v = n (decodeColourPair v) := by
  simp only [degreeChange, edgeVector_incident_decode hd, factorEdgeMass_sum, hd.overlap_sum]
  ring

theorem edgeVector_uniform : edgeVector uniformSpectralArray = uniformEdges := by
  funext e
  simp only [edgeVector, spectralEdgeMass, decoded_edge_adjacent, if_true, uniformEdges]
  change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) _ = _
  rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
  norm_num

/-- The overlap coordinate measured from the uniform overlap. -/
noncomputable def overlapPerturbation (n : Overlap) : OverlapVector :=
  fun v => n (decodeColourPair v) - 1 / 9

private theorem marginMember_encode :
    ∀ (a : Fin 6) (p : ColourPair),
      marginMember a (encodeColourPair p) =
        if a.val < 3 then (p.1.val == a.val % 3) else (p.2.val == a.val % 3) := by
  decide +kernel

theorem zeroMargins_of_row_column (n : Overlap) (hr : ∀ i, ∑ j : Fin 3, n (i, j) = 0)
    (hc : ∀ j, ∑ i : Fin 3, n (i, j) = 0) :
    ZeroMargins (fun v => n (decodeColourPair v)) := by
  intro a
  rw [← colourPairEquiv.sum_comp
    (fun v => if marginMember a v then n (decodeColourPair v) else 0)]
  change (∑ p : ColourPair, if marginMember a (encodeColourPair p) then
    n (decodeColourPair (encodeColourPair p)) else 0) = 0
  simp only [decode_encode_colourPair, marginMember_encode]
  by_cases ha : a.val < 3
  · simp only [ha, if_true, Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    by_cases hi : i.val == a.val % 3
    · simp only [hi, if_true, hr i]
    · simp [hi]
  · simp only [ha, if_false, Fintype.sum_prod_type_right]
    apply sum_eq_zero
    intro j _
    by_cases hj : j.val == a.val % 3
    · simp only [hj, if_true, hc j]
    · simp [hj]

theorem overlapPerturbation_zeroMargins {n : Overlap} (hn : IsOverlap n) :
    ZeroMargins (overlapPerturbation n) := by
  apply zeroMargins_of_row_column (fun p => n p - 1 / 9)
  · intro i
    rw [sum_sub_distrib, hn.2.1]
    norm_num [sum_const, nsmul_eq_mul]
  · intro j
    rw [sum_sub_distrib, hn.2.2]
    norm_num [sum_const, nsmul_eq_mul]

theorem overlapPerturbation_close {n : Overlap}
    (h : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) :
    ∀ v, |overlapPerturbation n v| ≤ 1 / 10000000 :=
  fun v => h (decodeColourPair v)

theorem degreeChange_uniformEdges (v : Fin 9) : degreeChange uniformEdges v = 1 / 9 := by
  norm_num [degreeChange, uniformEdges, sum_const, nsmul_eq_mul]

theorem edgeVector_degree_sub_uniform {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n)
    (v : Fin 9) :
    degreeChange (edgeVector d - uniformEdges) v = overlapPerturbation n v := by
  calc
    _ = degreeChange (edgeVector d) v - degreeChange uniformEdges v := by
      simp only [degreeChange, Pi.sub_apply, sum_sub_distrib, sub_div]
    _ = _ := by rw [edgeVector_degree hd, degreeChange_uniformEdges]; rfl

theorem edge_margin_tangent_of_degree {u : EdgeVector} {h : OverlapVector} (hm : ZeroMargins h)
    (hu : ∀ v, degreeChange u v = h v) (a : Fin 6) :
    ∑ e, (tangentEntry a e : ℝ) * u e = 0 := by
  rw [tangentEntry_sum]
  simp only [hu, hm a, mul_zero]

theorem edgeVector_margin_tangent {d : SpectralArray} {n : Overlap}
    (hn : IsOverlap n) (hd : IsSpectralArray d n) (a : Fin 6) :
    ∑ e, (tangentEntry a e : ℝ) * (edgeVector d e - uniformEdges e) = 0 :=
  edge_margin_tangent_of_degree (overlapPerturbation_zeroMargins hn)
    (edgeVector_degree_sub_uniform hd) a

theorem edgeVector_ne_uniformEdges {d : SpectralArray} {n : Overlap}
    (hd : IsSpectralArray d n) (hn : n ≠ uniformOverlap) : edgeVector d ≠ uniformEdges := by
  intro h
  apply hn
  funext p
  have hv := edgeVector_degree hd (encodeColourPair p)
  rw [h, degreeChange_uniformEdges, decode_encode_colourPair] at hv
  exact hv.symm

end QEDE060
