import Solutions.QEDE060.TiltedCycleCells
import Solutions.QEDE060.SecondMomentLaplace

/-!
# Configuration limit on multiples of six
-/

open Filter QEDE060
open scoped Topology

namespace OpenProblems.QEDE060

open FactorialCells

theorem mean_normalizedRainbow_sq_eq (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => (Pairing.normalizedRainbow m p) ^ 2) =
      SecondMomentConstants.secondMoment m / (SecondMomentConstants.firstMoment m) ^ 2 := by
  unfold Pairing.normalizedRainbow SecondMomentConstants.secondMoment SecondMomentConstants.firstMoment
  simp only [FiniteExperiment.mean, div_eq_mul_inv, mul_pow, inv_pow, mul_assoc, Finset.sum_mul]

/-- For the balanced orders, the remaining probabilistic input is the tilted
short-cycle factorial moment limit. -/
theorem tendsto_col3Prob_mul_six_of_cover_and_tilted {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true)
    (hTilt : ∀ k, MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) Pairing.normalizedRainbow
      (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j)))) :
    Tendsto (fun m : ℕ => col3Prob (6 * m)) atTop (𝓝 1) := by
  apply tendsto_col3Prob_mul_six_of_weighted_factorial_limits hTilt
  intro C hC
  have he := (DoubleRainbow.tendsto_normalized_secondMoment_of_cover hcover).eventually (gt_mem_nhds hC)
  filter_upwards [he] with m hm
  rw [mean_normalizedRainbow_sq_eq]
  exact hm

theorem tendsto_col3Prob_mul_six_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) :
    Tendsto (fun m : ℕ => col3Prob (6 * m)) atTop (𝓝 1) :=
  tendsto_col3Prob_mul_six_of_cover_and_tilted hcover tiltedCycle_factorialLimits

end OpenProblems.QEDE060
