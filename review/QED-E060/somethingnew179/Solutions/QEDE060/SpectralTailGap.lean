import Solutions.QEDE060.LocalOverlapMaximum
import Solutions.QEDE060.UniformSpectralUniqueness

/-!
# A uniform gap away from the maximizing spectral array

The overlap is determined by the row masses of the spectral array. Its
margins and the edge consistency conditions define a closed bounded domain.
-/

open Finset

namespace QEDE060

private noncomputable def spectralOverlap (d : SpectralArray) : Overlap :=
  fun p => ∑ s, d p s

private theorem continuous_spectralOverlap_at (p : ColourPair) :
    Continuous fun d : SpectralArray => spectralOverlap d p :=
  continuous_finsetSum _ fun s _ => continuous_apply_apply p s

/-- Spectral arrays with any normalized overlap. -/
def feasibleSpectralArrays : Set SpectralArray :=
  {d | ∃ n : Overlap, IsOverlap n ∧ IsSpectralArray d n}

theorem isClosed_feasibleSpectralArrays : IsClosed feasibleSpectralArrays := by
  have he : feasibleSpectralArrays =
      (⋂ p, ⋂ s, {d : SpectralArray | 0 ≤ d p s}) ∩
      (⋂ i, {d : SpectralArray | ∑ j : Fin 3, spectralOverlap d (i, j) = 1 / 3}) ∩
      (⋂ j, {d : SpectralArray | ∑ i : Fin 3, spectralOverlap d (i, j) = 1 / 3}) ∩
      (⋂ p, ⋂ q, {d : SpectralArray | spectralEdgeMass d p q = spectralEdgeMass d q p}) := by
    ext d
    simp only [feasibleSpectralArrays, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨n, hn, hd⟩
      have h : spectralOverlap d = n := funext hd.overlap_sum
      exact ⟨⟨⟨hd.nonnegative, h ▸ hn.2.1⟩, h ▸ hn.2.2⟩, hd.edge_symmetric⟩
    · intro h
      refine ⟨spectralOverlap d, ⟨?_, h.1.1.2, h.1.2⟩, ⟨h.1.1.1, fun _ => rfl, h.2⟩⟩
      intro p
      exact sum_nonneg fun s _ => h.1.1.1 p s
  rw [he]
  refine (((isClosed_iInter fun p => isClosed_iInter fun s =>
    isClosed_le continuous_const (continuous_apply_apply p s)).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_spectralOverlap_at (i, j))
        continuous_const
  · exact isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_spectralOverlap_at (i, j))
        continuous_const
  · exact isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_eq (continuous_spectralEdgeMass p q) (continuous_spectralEdgeMass q p)

theorem isCompact_feasibleSpectralArrays : IsCompact feasibleSpectralArrays := by
  refine (isCompact_Icc (a := (0 : SpectralArray)) (b := fun _ _ => 1 / 3)).of_isClosed_subset
    isClosed_feasibleSpectralArrays ?_
  intro d hd
  obtain ⟨n, hn, h⟩ := hd
  refine ⟨h.nonnegative, fun p s => ?_⟩
  calc
    d p s ≤ ∑ t, d p t := single_le_sum (fun t _ => h.nonnegative p t) (mem_univ s)
    _ = n p := h.overlap_sum p
    _ ≤ ∑ j : Fin 3, n (p.1, j) :=
      single_le_sum (fun j _ => hn.1 (p.1, j)) (mem_univ p.2)
    _ = 1 / 3 := hn.2.1 p.1

theorem logSpectralObjective_lt_of_cover_ne_uniform {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true)
    {n : Overlap} (hn : IsOverlap n) {d : SpectralArray} (hd : IsSpectralArray d n)
    (hne : d ≠ uniformSpectralArray) : logSpectralObjective d < uniformLogValue := by
  by_cases hu : n = uniformOverlap
  · subst n
    by_cases he : edgeVector d = LocalPeakGeometry.uniformEdges
    · exact logSpectralObjective_lt_at_uniform_edges hd he hne
    · exact logSpectralObjective_lt_near_uniform_of_edges_ne _ hn
        (fun _ => by norm_num [uniformOverlap]) d hd he
  · exact logSpectralObjective_lt_of_checked_cover logSpectralObjective_lt_near_uniform
      hcover hn hu hd

private def spectralTail (ε : ℝ) : Set SpectralArray :=
  feasibleSpectralArrays ∩ {d | ∃ p s, ε ≤ |d p s - uniformSpectralArray p s|}

private theorem isCompact_spectralTail (ε : ℝ) : IsCompact (spectralTail ε) := by
  have he :
      {d : SpectralArray | ∃ p s, ε ≤ |d p s - uniformSpectralArray p s|} =
      ⋃ p, ⋃ s, {d : SpectralArray | ε ≤ |d p s - uniformSpectralArray p s|} := by
    ext d
    simp
  refine isCompact_feasibleSpectralArrays.inter_right ?_
  rw [he]
  exact isClosed_iUnion_of_finite fun p => isClosed_iUnion_of_finite fun s =>
    isClosed_le continuous_const ((continuous_apply_apply p s).sub continuous_const).abs

/-- Outside a fixed positive coordinate neighbourhood, all feasible spectra
have a common positive gap below the uniform value. -/
theorem uniform_spectral_tail_gap {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n : Overlap}, IsOverlap n → ∀ {d : SpectralArray},
      IsSpectralArray d n → (∃ p s, ε ≤ |d p s - uniformSpectralArray p s|) →
        logSpectralObjective d ≤ uniformLogValue - η := by
  by_cases h : (spectralTail ε).Nonempty
  · obtain ⟨a, ha, hmax⟩ := (isCompact_spectralTail ε).exists_isMaxOn h
      continuous_logSpectralObjective.continuousOn
    obtain ⟨n, hn, hd⟩ := ha.1
    obtain ⟨p, s, hps⟩ := ha.2
    have hne : a ≠ uniformSpectralArray := by
      intro he
      simp only [he, sub_self, abs_zero] at hps
      exact hε.not_ge hps
    have hgap := logSpectralObjective_lt_of_cover_ne_uniform hcover hn hd hne
    refine ⟨uniformLogValue - logSpectralObjective a, sub_pos.mpr hgap, ?_⟩
    intro n' hn' d hd' hr
    have h' : logSpectralObjective d ≤ logSpectralObjective a :=
      hmax (show d ∈ spectralTail ε from ⟨⟨n', hn', hd'⟩, hr⟩)
    linarith only [h']
  · refine ⟨1, by norm_num, ?_⟩
    intro n hn d hd hr
    exact (h ⟨d, ⟨⟨n, hn, hd⟩, hr⟩⟩).elim

end QEDE060
