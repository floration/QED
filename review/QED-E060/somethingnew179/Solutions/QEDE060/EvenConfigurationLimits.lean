import Solutions.QEDE060.OrdinaryCycleCells

/-!
# The simplicity limit on all even orders
-/

open Filter Finset
open scoped Topology

namespace OpenProblems.QEDE060

open FactorialCells PoissonCells

theorem card_even_pos (m : ℕ) : 0 < Fintype.card (Pairing (2 * m)) := by
  have h : Fintype.card (Fin (2 * m) × Fin 5) = 2 * (5 * m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (Pairing.equivPerfect (2 * m)),
    PerfectPairing.card_eq_prod_odd h]
  exact Finset.prod_pos fun i _ => by omega

private noncomputable def experimentEven (m : ℕ) : FiniteExperiment :=
  let : Nonempty (Pairing (2 * m)) := Fintype.card_pos_iff.mp (card_even_pos m)
  FiniteExperiment.uniform (Pairing (2 * m))

private def shortLength (i : Fin 2) : ℕ := i.val + 1

private theorem shortLength_pos (i : Fin 2) : 0 < shortLength i := Nat.succ_pos _

private noncomputable def shortCycles (m : ℕ) (p : Pairing (2 * m)) (i : Fin 2) : ℕ :=
  @CycleWitness.cycleCount (2 * m) p (shortLength i) ⟨(shortLength_pos i).ne'⟩

private theorem shortCycles_zero_iff_simple (m : ℕ) (p : Pairing (2 * m)) :
    shortCycles m p = (fun _ => 0) ↔ p ∈ simplePairings (2 * m) := by
  have h₀ : shortCycles m p 0 = p.loopEvents.ncard := CycleWitness.cycleCount_one p
  have h₁ : shortCycles m p 1 = p.doubleEvents.ncard := CycleWitness.cycleCount_two p
  rw [p.mem_simplePairings_iff_no_short_cycles]
  constructor
  · intro h
    exact ⟨h₀.symm.trans (congrFun h 0), h₁.symm.trans (congrFun h 1)⟩
  · intro ⟨h0,h1⟩
    funext i
    fin_cases i
    · exact h₀.trans h0
    · exact h₁.trans h1

private theorem shortCycle_factorialLimits :
    MixedFactorialLimits experimentEven shortCycles (fun _ _ => 1)
      (fun i => cycleRate (shortLength i)) := by
  classical
  intro r
  have hlen : Function.Injective shortLength := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have h : Tendsto (fun m => CycleWitness.mixedMean shortLength r shortLength_pos (2*m)) atTop
      (𝓝 (∏ j, cycleRate (shortLength j) ^ r j)) :=
    CycleWitness.tendsto_mixedMean_even shortLength r shortLength_pos hlen
  apply h.congr'
  refine .of_forall fun m => ?_
  unfold CycleWitness.mixedMean
  change (∑ p : Pairing (2 * m), ((∏ j, (shortCycles m p j).descFactorial (r j) : ℕ) : ℝ)) /
    Fintype.card (Pairing (2 * m)) = ∑ p : Pairing (2 * m),
      (Fintype.card (Pairing (2 * m)) : ℝ)⁻¹ * (1 * ∏ j, ((shortCycles m p j).descFactorial (r j) : ℝ))
  simp only [Nat.cast_prod, div_eq_mul_inv, sum_mul, one_mul]
  apply sum_congr rfl
  intro p _
  exact mul_comm _ _

/-- The probability of a simple configuration on `2*m` vertices tends to `exp (-6)`. -/
theorem tendsto_pairingFraction_simple_even :
    Tendsto (fun m => pairingFraction (simplePairings (2 * m))) atTop (𝓝 (Real.exp (-6))) := by
  have h := tendsto_weighted_on_of_mixedFactorialLimits experimentEven shortCycles (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun i => cycleRate (shortLength i)) shortCycle_factorialLimits (fun _ => 0)
  rw [Fin.prod_univ_two, show shortLength 0 = 1 from rfl, show shortLength 1 = 2 from rfl,
    cycleRate_one, cycleRate_two] at h
  simp only [poisson, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, ← Real.exp_add,
    show -(2 : ℝ) + -4 = -6 by norm_num] at h
  refine h.congr' (.of_forall fun m => ?_)
  let : Nonempty (Pairing (2*m)) := Fintype.card_pos_iff.mp (card_even_pos m)
  calc
    _ = (({p : Pairing (2*m) | shortCycles m p = (fun _ => 0)} : Set (Pairing (2*m))).ncard : ℝ) /
        Fintype.card (Pairing (2*m)) := FiniteExperiment.uniform_probability (fun p : Pairing (2*m) => shortCycles m p = (fun _ => 0))
    _ = _ := by
      have he : {p : Pairing (2*m) | shortCycles m p = (fun _ => 0)} = simplePairings (2*m) :=
        Set.ext fun p => shortCycles_zero_iff_simple m p
      rw [he]
      rfl

end OpenProblems.QEDE060
