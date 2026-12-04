import Solutions.QEDE060.BalancedFirstMoment
import Solutions.QEDE060.DisjointCycleMoments
import Solutions.QEDE060.MarkedCycleColourCount

/-!
# Transfer the fixed-colour disjoint-cycle count to the rainbow tilt
-/

namespace OpenProblems.QEDE060.CycleWitness

open Rainbow BalancedFirstMoment Filter
open scoped Topology

variable {ι : Type*}

private def canonicalLabels {m : ℕ} (e : BalancedFirstMoment.Label m) :
    CycleWitness.Label ι (6*m) ≃ ColourPlacement ι m :=
  (Equiv.embeddingCongr (Equiv.refl ι) e).prodCongr (Equiv.refl _)

private theorem realizes_iff_canonical {m : ℕ} (σ : Equiv.Perm ι) (e : BalancedFirstMoment.Label m)
    (p : Pairing (6*m)) (l : CycleWitness.Label ι (6*m)) :
    Realizes σ p l ↔ canonicalRealizes σ (canonPairing e p) (canonicalLabels e l) := by
  have he (i : ι) (b : Bool) : cycleStub (placementWithColour (canonicalLabels e l)) (i,b) =
      labelHalfEdge e (stub l i b) := rfl
  simp only [Realizes,canonicalRealizes,he]
  constructor
  · intro h i
    rw [← h i]
    exact canon_apply e p (l.1 i) (l.2 i false)
  · intro h i
    exact (labelHalfEdge e).injective ((canon_apply e p (l.1 i) (l.2 i false)).symm.trans (h i))

theorem rootedCount_eq_canonical {m : ℕ} (σ : Equiv.Perm ι) (e : BalancedFirstMoment.Label m)
    (p : Pairing (6*m)) : rootedCount σ p = canonicalRootedCount σ (canonPairing e p) := by
  unfold rootedCount canonicalRootedCount
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr ((canonicalLabels e).subtypeEquiv (realizes_iff_canonical σ e p))

theorem tilted_meanRooted_eq_canonical [Fintype ι] (σ : Equiv.Perm ι) (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p * (rootedCount σ p : ℝ)) =
      meanCanonicalRooted σ m := by
  rw [tilted_mean_eq_canonical m (fun p => (rootedCount σ p : ℝ))
    (fun q => (canonicalRootedCount σ q : ℝ))
    (fun e p => congrArg (Nat.cast : ℕ → ℝ) (rootedCount_eq_canonical σ e p)),
    meanCanonicalRooted_eq_pairing_sum]

/-- The unconstrained rainbow-tilted rooted disjoint count converges to the colour-word sum. -/
theorem tendsto_tilted_meanRooted [Fintype ι] (σ : Equiv.Perm ι) :
    Tendsto (fun m => (Pairing.experimentMulSix m).mean (fun p =>
      Pairing.normalizedRainbow m p * (rootedCount σ p : ℝ))) atTop
        (𝓝 (colourWordSum σ)) := by
  exact (tendsto_meanCanonicalRooted σ).congr'
    (Eventually.of_forall fun m => (tilted_meanRooted_eq_canonical σ m).symm)

end OpenProblems.QEDE060.CycleWitness
