import Solutions.QEDE060.BalancedConditioning
import Solutions.QEDE060.CycleShortWitness
import Solutions.QEDE060.IntersectingCycleBounds
import Solutions.QEDE060.MixedFactorialCells

/-!
# Joint cell limits for the ordinary cycle counts

The abstract moment theorem applies to each fixed finite list of cycle
lengths in the five-regular configuration model. Its first two counts are
the existing loop and double-edge counts used to check simplicity.
-/

namespace OpenProblems.QEDE060

open Filter
open scoped Topology
open FactorialCells PoissonCells

/-- The two short counts followed by a fixed number of longer counts. -/
abbrev CycleIndex (k : ℕ) := Unit ⊕ Unit ⊕ Fin k

def cycleLength {k : ℕ} : CycleIndex k → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr i) => i.val+3

theorem cycleLength_pos {k : ℕ} (i : CycleIndex k) : 0 < cycleLength i := by
  rcases i with _ | (_ | i) <;> simp [cycleLength]

theorem cycleLength_injective (k : ℕ) : Function.Injective (cycleLength (k := k)) := by
  rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) h <;> simp [cycleLength, Fin.ext_iff] at h ⊢
  all_goals omega

private def unpack {k : ℕ} (c : Cell k) : CycleIndex k → ℕ
  | .inl _ => c.1
  | .inr (.inl _) => c.2.1
  | .inr (.inr i) => c.2.2 i

private theorem unpack_injective (k : ℕ) : Function.Injective (unpack (k := k)) := by
  intro c d h
  exact Prod.ext (congrFun h (.inl ())) (Prod.ext (congrFun h (.inr (.inl ())))
    (funext fun i => congrFun h (.inr (.inr i))))

/-- The actual number of cycles of a positive length in the pairing. -/
noncomputable def cycleObservation (m length : ℕ) (p : Pairing (6*m)) : ℕ :=
  if h : 0 < length then @CycleWitness.cycleCount (6*m) p length ⟨h.ne'⟩ else 0

/-- The finite vector used for the ordinary and tilted moment limits. -/
noncomputable def cycleVector (k m : ℕ) (p : Pairing (6*m)) (j : CycleIndex k) : ℕ :=
  @CycleWitness.cycleCount (6*m) p (cycleLength j) ⟨(cycleLength_pos j).ne'⟩

private theorem cycleVector_eq_unpack (k m : ℕ) (p : Pairing (6*m)) :
    cycleVector k m p = unpack (Pairing.counts cycleObservation k m p) := by
  funext i
  rcases i with u | (u | j)
  · exact CycleWitness.cycleCount_one p
  · exact CycleWitness.cycleCount_two p
  · simp [cycleVector, cycleLength, unpack, Pairing.counts, cycleObservation]

private theorem on_counts_eq (k m : ℕ) (c : Cell k) (w : Pairing (6*m) → ℝ) :
    (Pairing.experimentMulSix m).on (fun p => Pairing.counts cycleObservation k m p = c) w =
      (Pairing.experimentMulSix m).on (fun p => cycleVector k m p = unpack c) w := by
  apply (Pairing.experimentMulSix m).on_congr
  intro p
  have h := cycleVector_eq_unpack k m p
  exact ⟨fun hp => h.trans (congrArg unpack hp), fun hp => unpack_injective k (h.symm.trans hp)⟩

private theorem prod_poisson_eq (k : ℕ) (c : Cell k) (rate : CycleIndex k → ℝ) :
    (∏ j, poisson (rate j) (unpack c j)) =
      poisson (rate (.inl ())) c.1 * (poisson (rate (.inr (.inl ()))) c.2.1 *
        ∏ i : Fin k, poisson (rate (.inr (.inr i))) (c.2.2 i)) := by
  simp [Fintype.prod_sum_type, unpack]

theorem ordinaryCycle_factorialLimits (k : ℕ) :
    MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) (fun _ _ => 1)
      (fun j => cycleRate (cycleLength j)) := by
  classical
  intro r
  have hIndex : Tendsto (fun m : ℕ => 3*m) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m (hm : N ≤ m) => by omega)
  have h := (CycleWitness.tendsto_mixedMean_even cycleLength r cycleLength_pos (cycleLength_injective k)).comp hIndex
  have hmul (m : ℕ) : 2*(3*m) = 6*m := by omega
  have hmean (m : ℕ) :
      (Pairing.experimentMulSix m).mean (fun p => (1 : ℝ) *
        ∏ j, ((cycleVector k m p j).descFactorial (r j) : ℝ)) =
      CycleWitness.mixedMean cycleLength r cycleLength_pos (6*m) := by
    change (∑ p : Pairing (6*m), (Fintype.card (Pairing (6*m)) : ℝ)⁻¹ *
      ((1 : ℝ) * ∏ j, ((cycleVector k m p j).descFactorial (r j) : ℝ))) = _
    unfold CycleWitness.mixedMean
    simp_rw [Nat.cast_prod, one_mul, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  simpa only [Function.comp_def, hmul, ← hmean, cycleRate] using h

/-- The ordinary joint Poisson cell limit needed for small-subgraph conditioning. -/
theorem tendsto_ordinaryCycle_cells (k : ℕ) (c : Cell k) :
    Tendsto (fun m => (Pairing.experimentMulSix m).probability
      (fun p => Pairing.counts cycleObservation k m p = c)) atTop
      (𝓝 (cellMass 2 4 (fun i => cycleRate (i+3)) k c)) := by
  have h := tendsto_weighted_on_of_mixedFactorialLimits Pairing.experimentMulSix (cycleVector k)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun j => cycleRate (cycleLength j))
    (ordinaryCycle_factorialLimits k) (unpack c)
  rw [prod_poisson_eq] at h
  simp only [cycleLength, cycleRate_one, cycleRate_two] at h
  exact h.congr' (.of_forall fun m => (on_counts_eq k m c (fun _ => 1)).symm)

private theorem normalizedRainbow_nonneg (m : ℕ) (p : Pairing (6*m)) :
    0 ≤ Pairing.normalizedRainbow m p := by
  unfold Pairing.normalizedRainbow FiniteExperiment.mean
  exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ =>
    mul_nonneg ((Pairing.experimentMulSix m).mass_nonneg q) (Nat.cast_nonneg _))

private theorem prod_tilted_poisson_eq (k : ℕ) (c : Cell k) :
    (∏ j : CycleIndex k, poisson (cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j))) (unpack c j)) =
      cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c := by
  rw [prod_poisson_eq]
  simp only [cycleLength, cycleRate_one, cycleRate_two, cycleShift_one, cycleShift_two]
  simp_rw [← changed_mean]
  unfold cellTilt cellMass
  rw [Finset.prod_mul_distrib]
  ring

/-- The tilted mixed factorial limits imply the needed tilted cell limits. -/
theorem tendsto_tiltedCycle_cells_of_moments (k : ℕ) (c : Cell k)
    (hTilt : MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) Pairing.normalizedRainbow
      (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j)))) :
    Tendsto (fun m => (Pairing.experimentMulSix m).on
      (fun p => Pairing.counts cycleObservation k m p = c) (Pairing.normalizedRainbow m)) atTop
      (𝓝 (cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c)) := by
  have h := tendsto_weighted_on_of_mixedFactorialLimits Pairing.experimentMulSix (cycleVector k)
    Pairing.normalizedRainbow normalizedRainbow_nonneg
    (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j))) hTilt (unpack c)
  rw [prod_tilted_poisson_eq] at h
  exact h.congr' (.of_forall fun m => (on_counts_eq k m c (Pairing.normalizedRainbow m)).symm)

/-- Only the rainbow-tilted moments and second moment estimate remain as inputs at residue zero. -/
theorem tendsto_col3Prob_mul_six_of_weighted_factorial_limits
    (hTilt : ∀ k, MixedFactorialLimits Pairing.experimentMulSix (cycleVector k) Pairing.normalizedRainbow
      (fun j => cycleRate (cycleLength j) * (1 + cycleShift (cycleLength j))))
    (hSecond : ∀ C > Real.exp cycleCorrectionSum,
      ∀ᶠ m in atTop, (Pairing.experimentMulSix m).mean (fun p => (Pairing.normalizedRainbow m p)^2) < C) :
    Tendsto (fun m : ℕ => col3Prob (6*m)) atTop (𝓝 1) :=
  tendsto_col3Prob_mul_six_of_poisson_limits cycleObservation tendsto_ordinaryCycle_cells
    (fun k c => tendsto_tiltedCycle_cells_of_moments k c (hTilt k)) hSecond

end OpenProblems.QEDE060
