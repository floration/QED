import Solutions.QEDE060.CycleColourTrace
import Solutions.QEDE060.OrdinaryCycleCells

/-!
# Mixed rainbow-tilted cycle moments from the vanishing overlap bound
-/

namespace OpenProblems.QEDE060

open Filter FactorialCells PoissonCells
open scoped Topology

namespace CycleWitness

/-- The overlap contribution in the rainbow-weighted moments. -/
noncomputable def tiltedIntersectingMean {ι : Type*} (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (m : ℕ) : ℝ :=
  (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p *
    (intersectingMarkedCount p length multiplicity hLength : ℝ))

/-- Disjoint marked-cycle limits give the full tilted factorial moments once overlaps vanish. -/
theorem tendsto_tilted_mixed_of_intersecting {ι : Type*} [Fintype ι] (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j)
    (hIntersecting : Tendsto (tiltedIntersectingMean length multiplicity hLength) atTop (𝓝 0)) :
    Tendsto (fun m => (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p *
      ∏ j, ((@cycleCount (6*m) p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j) : ℝ)))
      atTop (𝓝 (∏ j, (cycleRate (length j) * (1 + cycleShift (length j))) ^ multiplicity j)) := by
  classical
  let l (j : Σ j, Fin (multiplicity j)) := length j.1
  have hl (j : Σ j, Fin (multiplicity j)) : 0 < l j := hLength j.1
  have h := (tendsto_tilted_meanDisjointCount l hl).add hIntersecting
  simp only [l,add_zero,Fintype.prod_sigma,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  apply h.congr'
  refine Eventually.of_forall fun m => ?_
  let w (p : Pairing (6*m)) := (Pairing.experimentMulSix m).mass p * Pairing.normalizedRainbow m p
  let a (p : Pairing (6*m)) : ℝ := (disjointCount p l hl : ℝ)
  let b (p : Pairing (6*m)) : ℝ := (intersectingMarkedCount p length multiplicity hLength : ℝ)
  let c (p : Pairing (6*m)) : ℝ :=
    ∏ j, ((@cycleCount (6*m) p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j) : ℝ)
  have hc (p : Pairing (6*m)) : c p = a p + b p := by
    unfold c a b l
    rw [← Nat.cast_prod,mixed_count_split p length multiplicity hLength,Nat.cast_add]
  change ((∑ p : Pairing (6*m), (Pairing.experimentMulSix m).mass p *
      (Pairing.normalizedRainbow m p * a p)) +
    (∑ p : Pairing (6*m), (Pairing.experimentMulSix m).mass p *
      (Pairing.normalizedRainbow m p * b p))) =
    ∑ p : Pairing (6*m), (Pairing.experimentMulSix m).mass p *
      (Pairing.normalizedRainbow m p * c p)
  simp_rw [← mul_assoc]
  change ((∑ p, w p * a p) + ∑ p, w p * b p) = ∑ p, w p * c p
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add,hc]

end CycleWitness

theorem tiltedCycle_factorialLimits_of_intersecting (k : ℕ)
    (hIntersecting : ∀ r : CycleIndex k → ℕ,
      Tendsto (CycleWitness.tiltedIntersectingMean cycleLength r cycleLength_pos) atTop (𝓝 0)) :
    MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) Pairing.normalizedRainbow
      (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j))) := by
  intro r
  exact CycleWitness.tendsto_tilted_mixed_of_intersecting cycleLength r cycleLength_pos (hIntersecting r)

/-- Joint factorial limits under rainbow weighting for every fixed list of short cycle lengths. -/
theorem tiltedCycle_factorialLimits (k : ℕ) :
    MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) Pairing.normalizedRainbow
      (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j))) :=
  tiltedCycle_factorialLimits_of_intersecting k fun r =>
    CycleWitness.tendsto_tiltedIntersectingMean cycleLength r cycleLength_pos (cycleLength_injective k)

/-- Tilted joint Poisson cell limits for the five-regular model. -/
theorem tendsto_tiltedCycle_cells (k : ℕ) (c : Cell k) :
    Tendsto (fun m => (Pairing.experimentMulSix m).on
      (fun p => Pairing.counts cycleObservation k m p = c) (Pairing.normalizedRainbow m)) atTop
      (𝓝 (cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c)) :=
  tendsto_tiltedCycle_cells_of_moments k c (tiltedCycle_factorialLimits k)

end OpenProblems.QEDE060
