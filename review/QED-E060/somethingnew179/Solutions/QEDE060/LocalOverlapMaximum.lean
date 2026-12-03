import Solutions.QEDE060.LocalAffineLower
import Solutions.QEDE060.LocalGibbsUpper
import Solutions.QEDE060.OverlapMaximum

/-!
# Strict local overlap maximum

Within the edge ball the Gibbs majorant loses a fixed multiple of the squared
edge distance. Outside the ball, the affine witness and a concave majorant at
the intervening sphere point give a strict comparison on the same fibre.
-/

open Finset
open QEDE060.UniformHessian QEDE060.LocalPeakGeometry QEDE060.LocalPeakQuantitative

namespace QEDE060

private theorem envelope_le_uniform_sub_distance {n : Overlap} {m : EdgeVector}
    (hn : IsOverlap n) (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hdegree : ∀ v, degreeChange m v = n (decodeColourPair v))
    (hball : distanceSq m uniformEdges ≤ 1 / 10000000000) :
    regularizedRowsEnvelope n (localUpperWeights n m) 0 (rowsOfEdges m) ≤
      uniformLogValue - (1 / 8 : ℝ) * distanceSq m uniformEdges := by
  have h := upper_bound (m - uniformEdges) (fun v => n (decodeColourPair v))
    (fun v => overlap_inv_of_close hclose (decodeColourPair v))
    (edge_margin_tangent_of_degree (overlapPerturbation_zeroMargins hn) (degreeChange_sub_uniform hdegree))
  change upperCorrection (m - uniformEdges) (fun v => n (decodeColourPair v)) ≤
    -(1 / 8 : ℝ) * distanceSq m uniformEdges at h
  linarith only [localRowsEnvelope_upper hn hclose hdegree hball, h]

theorem logSpectralObjective_le_local_ball {n : Overlap} {d : SpectralArray}
    (hn : IsOverlap n) (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (hd : IsSpectralArray d n) (hball : distanceSq (edgeVector d) uniformEdges ≤ 1 / 10000000000) :
    logSpectralObjective d ≤ uniformLogValue - (1 / 8 : ℝ) * distanceSq (edgeVector d) uniformEdges := by
  have hp := overlap_pos_of_close hclose
  have hm (p : ColourPair) (i : Fin 4) : 0 < spectralFactorRows d p i := by
    rw [← rowsOfEdges_edgeVector hd]
    exact edgeCoordinate_pos_of_ball hball _
  have h := logSpectralObjective_le_rowsEnvelope_zero hp hd (localUpperWeights_pos hp hball) hm
  rw [← rowsOfEdges_edgeVector hd] at h
  exact h.trans (envelope_le_uniform_sub_distance hn hclose (edgeVector_degree hd) hball)

/-- Every feasible array at a nearby, nonuniform overlap has strictly lower value. -/
theorem logSpectralObjective_lt_near_uniform_of_edges_ne (n : Overlap) (hn : IsOverlap n)
    (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (d : SpectralArray) (hd : IsSpectralArray d n) (hne : edgeVector d ≠ uniformEdges) :
    logSpectralObjective d < uniformLogValue := by
  have hp := overlap_pos_of_close hclose
  let m := edgeVector d
  by_cases hb : distanceSq m uniformEdges ≤ 1 / 10000000000
  · have hnot : ¬ ∀ e, m e = uniformEdges e := fun h => hne (funext h)
    obtain ⟨e, he⟩ := not_forall.mp hnot
    have hpos : 0 < distanceSq m uniformEdges :=
      (sq_pos_of_ne_zero (sub_ne_zero.mpr he)).trans_le
        (single_le_sum (fun j _ => sq_nonneg (m j - uniformEdges j)) (mem_univ e))
    linarith only [logSpectralObjective_le_local_ball hn hclose hd hb, hpos]
  · let m₀ := liftedEdges (overlapPerturbation n)
    let d₀ := affineSpectralArray n m₀
    have hwitness : IsSpectralArray d₀ n ∧ edgeVector d₀ = m₀ ∧
        distanceSq m₀ uniformEdges ≤ 45 / 100000000000000 ∧
        uniformLogValue - 7 * (45 / 100000000000000) ≤ logSpectralObjective d₀ :=
      affineLiftedSpectralArray_local_witness hn hclose
    obtain ⟨hd₀, hedges₀, hnear₀, hlower₀⟩ := hwitness
    have hball₀ : distanceSq m₀ uniformEdges ≤ (1 / 10000000000 : ℝ) := hnear₀.trans (by norm_num)
    obtain ⟨t, ht, hsphere⟩ := exists_segmentPoint_on_sphere hball₀ (le_of_not_ge hb)
    let mₛ : EdgeVector := (1 - t) • m₀ + t • m
    have hballₛ : distanceSq mₛ uniformEdges ≤ 1 / 10000000000 := hsphere.le
    have hdegreeₛ (v : Fin 9) : degreeChange mₛ v = n (decodeColourPair v) := by
      change degreeChange ((1 - t) • m₀ + t • m) v = _
      rw [degreeChange_mix, ← hedges₀, edgeVector_degree hd₀, edgeVector_degree hd]
      ring
    have hrows : rowsOfEdges mₛ = (1 - t) • spectralFactorRows d₀ + t • spectralFactorRows d := by
      change rowsOfEdges ((1 - t) • m₀ + t • m) = _
      rw [map_add, map_smul, map_smul, ← hedges₀, rowsOfEdges_edgeVector hd₀, rowsOfEdges_edgeVector hd]
    have hrows_pos (p : ColourPair) (i : Fin 4) : 0 < rowsOfEdges mₛ p i :=
      edgeCoordinate_pos_of_ball hballₛ _
    have hsphereBound : regularizedRowsEnvelope n (localUpperWeights n mₛ) 0 (rowsOfEdges mₛ) <
        logSpectralObjective d₀ := by
      have h := envelope_le_uniform_sub_distance hn hclose hdegreeₛ hballₛ
      have he : distanceSq mₛ uniformEdges = (1 / 10000000000 : ℝ) := hsphere
      rw [he] at h
      linarith only [h, hlower₀, liftLoss_lt_sphereLoss]
    rw [hrows] at hrows_pos hsphereBound
    have hdlt := logSpectralObjective_lt_of_rowsEnvelope_segment hp hd₀ hd
      (localUpperWeights_pos hp hballₛ) (sub_nonneg.mpr ht.2) ht.1 (by ring) hrows_pos hsphereBound
    have hball_d₀ : distanceSq (edgeVector d₀) uniformEdges ≤ 1 / 10000000000 := hedges₀ ▸ hball₀
    have hnonneg : 0 ≤ distanceSq (edgeVector d₀) uniformEdges := sum_nonneg fun _ _ => sq_nonneg _
    exact hdlt.trans_le ((logSpectralObjective_le_local_ball hn hclose hd₀ hball_d₀).trans (by linarith))

theorem logSpectralObjective_lt_near_uniform (n : Overlap) (hn : IsOverlap n) (hne : n ≠ uniformOverlap)
    (hclose : ∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000)
    (d : SpectralArray) (hd : IsSpectralArray d n) : logSpectralObjective d < uniformLogValue :=
  logSpectralObjective_lt_near_uniform_of_edges_ne n hn hclose d hd (edgeVector_ne_uniformEdges hd hne)

/-- A checked replay of the finite cover implies the full maximum hypothesis. -/
theorem logOverlapMaximum_lt_of_cover {tree : CoverTree OverlapLeaf}
    (h : checkOverlapCover tree initialOverlapGrid = true)
    {n : Overlap} (hn : IsOverlap n) (hne : n ≠ uniformOverlap) :
    logOverlapMaximum n < logOverlapMaximum uniformOverlap :=
  logOverlapMaximum_lt_of_checked_cover logSpectralObjective_lt_near_uniform h hn hne

end QEDE060
