import Solutions.QEDE060.FactorTangent
import Solutions.QEDE060.SpectralFeasibility
import Solutions.QEDE060.SpectralSymmetry

/-!
# Reduction of the overlap maximum to the two certificates

The tangent estimates and colour symmetries apply to feasible spectral arrays
directly. The remaining analytic premise concerns the small uniform box.
-/

open Finset

namespace QEDE060

theorem logSpectralObjective_le_at_uniform {d : SpectralArray}
    (hd : IsSpectralArray d uniformOverlap) : logSpectralObjective d ≤ uniformLogValue := by
  let x : Fin 4 → ℝ := fun _ => 1
  let μ : Fin 4 → ℝ := fun _ => 5 / 4
  have hx : ∀ i, 0 < x i := fun _ => by norm_num [x]
  have hμ : ∀ i, 0 < μ i := fun _ => by norm_num [μ]
  have hxcast : x = (fun i => ((fun _ : Fin 4 => (1 : ℕ)) i : ℝ)) := by
    funext i
    norm_num [x]
  have hP : partition x = 900 := by
    rw [hxcast, ← partitionNat_cast]
    exact_mod_cast (by decide : partitionNat (fun _ => 1) = 900)
  have hM (i : Fin 4) : firstMoment x i = 1125 := by
    rw [hxcast, ← firstMomentNat_cast]
    exact_mod_cast ((by decide : ∀ i : Fin 4, firstMomentNat (fun _ => 1) i = 1125) i)
  have ht (y : Fin 4 → ℝ) (hy : ∀ i, 0 < y i) :
      partition y ≤ partition x * (∑ i, (μ i / 5) * (y i / x i) ^ 2) ^ (5 / 2 : ℝ) := by
    have harg (i : Fin 4) : firstMoment x i / (5 * partition x) = μ i / 5 := by
      rw [hM, hP]
      norm_num [μ]
    simpa only [harg] using partition_tangent_bound covarianceCertificateChecks_true x y hx hy
  rw [← logSpectralObjective_uniform]
  apply sum_le_sum
  intro p _
  have hmass : ∑ s, d p s = (1 / 9 : ℝ) := hd.overlap_sum p
  have h := logFactor_le_of_normalized_bound (hd.nonnegative p) hmass
    (fun u hu hu₁ => logFactor_le_of_partition_tangent hx hμ ht hu hu₁)
  change logFactor (d p) ≤ logFactor (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s)
  rw [logFactor_scale _ (by norm_num) _ uniformSpectrumProbability_sum, logFactor_uniform_eq]
  simp only [hP, x, μ, Real.log_one, sub_zero, ← sum_mul, factorEdgeMass_sum, hmass] at h
  linarith only [h]

/-- A fixed overlap admits no competing objective value outside the local equality point. -/
theorem logSpectralObjective_lt_of_checked_cover
    (hnear : ∀ (n : Overlap), IsOverlap n → n ≠ uniformOverlap →
      (∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) →
      ∀ d : SpectralArray, IsSpectralArray d n → logSpectralObjective d < uniformLogValue)
    {tree : CoverTree OverlapLeaf} (hcover : checkOverlapCover tree initialOverlapGrid = true)
    {n : Overlap} (hn : IsOverlap n) (hne : n ≠ uniformOverlap)
    {d : SpectralArray} (hd : IsSpectralArray d n) : logSpectralObjective d < uniformLogValue := by
  obtain ⟨a, y, hy, rfl⟩ := isOverlap_has_sorted_representative hn
  rw [← initialOverlapGrid_realize] at hy
  have hyOverlap := a.isOverlap_of_comp hn
  have hyne : y ≠ uniformOverlap := by
    rintro rfl
    exact hne rfl
  rw [← a.logSpectralObjective_transport d]
  have hfeasible := a.transportSpectralArray_feasible hd
  rcases checkOverlapCover_classify (by decide) hcover y hy with hlocal | ⟨t, ht, hbound⟩
  · exact hnear y hyOverlap hyne hlocal _ hfeasible
  · exact (t.logSpectralObjective_le ht hfeasible).trans_lt hbound

noncomputable def logOverlapMaximum (n : Overlap) : ℝ :=
  sSup (logSpectralObjective '' {d : SpectralArray | IsSpectralArray d n})

private theorem logOverlapMaximum_eq_of_isGreatest {n : Overlap} {d : SpectralArray}
    (hd : IsSpectralArray d n)
    (hmax : ∀ e, IsSpectralArray e n → logSpectralObjective e ≤ logSpectralObjective d) :
    logOverlapMaximum n = logSpectralObjective d := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨d, hd, rfl⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact hmax e he

theorem logOverlapMaximum_uniform : logOverlapMaximum uniformOverlap = uniformLogValue := by
  rw [logOverlapMaximum_eq_of_isGreatest uniformSpectralArray_feasible
    (fun _ hd => logSpectralObjective_uniform ▸ logSpectralObjective_le_at_uniform hd),
    logSpectralObjective_uniform]

/-- The two remaining certificate premises imply the maximum hypothesis. -/
theorem logOverlapMaximum_lt_of_checked_cover
    (hnear : ∀ (n : Overlap), IsOverlap n → n ≠ uniformOverlap →
      (∀ p, |n p - (1 / 9 : ℝ)| ≤ 1 / 10000000) →
      ∀ d : SpectralArray, IsSpectralArray d n → logSpectralObjective d < uniformLogValue)
    {tree : CoverTree OverlapLeaf} (hcover : checkOverlapCover tree initialOverlapGrid = true)
    {n : Overlap} (hn : IsOverlap n) (hne : n ≠ uniformOverlap) :
    logOverlapMaximum n < logOverlapMaximum uniformOverlap := by
  obtain ⟨d, hd, hmax⟩ := isOverlap_has_maximizing_spectralArray hn
  rw [logOverlapMaximum_eq_of_isGreatest hd hmax, logOverlapMaximum_uniform]
  exact logSpectralObjective_lt_of_checked_cover hnear hcover hn hne hd

end QEDE060
