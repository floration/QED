import Solutions.QEDE060.PairingCount
import Solutions.QEDE060.PairingSimplicity
import Solutions.QEDE060.CycleParameters
import Solutions.QEDE060.PoissonCellMoments

/-!
# The divisible-by-six graph limit from configuration moments

Define the random variable counting locally rainbow balanced colourings
of a pairing. The ordinary and tilted cycle-count cell limits, together
with the normalized second moment bound, imply the required limit for
labelled simple graphs on a multiple of six vertices.
-/

namespace OpenProblems.QEDE060

open Filter
open scoped Topology

namespace FiniteExperiment

/-- Assign the same mass to every outcome. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteExperiment where
  Outcome := α
  mass _ := (Fintype.card α : ℝ)⁻¹
  mass_nonneg _ := inv_nonneg.mpr (by positivity)
  sum_mass := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ hc]

theorem uniform_probability {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    (uniform α).probability p = ({x | p x}.ncard : ℝ) / Fintype.card α := by
  classical
  have h : {x | p x}.toFinset = (Finset.univ : Finset α).filter p := by
    ext x
    simp
  unfold probability on mean
  change (∑ x : α, (Fintype.card α : ℝ)⁻¹ * (if p x then 1 else 0)) = _
  rw [Set.ncard_eq_toFinset_card', h, div_eq_mul_inv]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end FiniteExperiment

namespace Pairing

/-- A proper pairing colouring in which both other colours occur around every vertex. -/
def LocallyRainbow {n : ℕ} (p : Pairing n) (c : Fin n → Fin 3) : Prop :=
  (∀ a, c a.1 ≠ c (p.partner a).1) ∧
  ∀ v j, j ≠ c v → ∃ s : Fin 5, c (p.partner (v,s)).1 = j

/-- On six times m vertices, all three labelled classes have two times m vertices. -/
def balancedRainbowColourings {m : ℕ} (p : Pairing (6*m)) : Set (Fin (6*m) → Fin 3) :=
  {c | p.LocallyRainbow c ∧ ∀ j, {v | c v = j}.ncard = 2*m}

theorem mem_colourablePairings_of_rainbow {m : ℕ} {p : Pairing (6*m)}
    (hs : p ∈ simplePairings (6*m)) {c : Fin (6*m) → Fin 3} (hc : p.LocallyRainbow c) :
    p ∈ colourablePairings (6*m) := by
  rcases hs with ⟨G, hG, hp⟩
  have hReal := (p.simpleGraph_eq_some_iff G).mp hp
  refine ⟨G, ⟨hG, ⟨SimpleGraph.Coloring.mk c ?_⟩⟩, hp⟩
  intro u v huv
  obtain ⟨i, hi⟩ := (hReal.bijective u).2 ⟨v,huv⟩
  have hv : (p.partner (u,i)).1 = v := congrArg Subtype.val hi
  simpa only [hv] using hc.1 (u,i)

private theorem card_mul_six_pos (m : ℕ) : 0 < Fintype.card (Pairing (6*m)) := by
  have hHalf : Fintype.card (Fin (6*m) × Fin 5) = 2*(15*m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivPerfect (6*m)),
    PerfectPairing.card_eq_prod_odd hHalf]
  exact Finset.prod_pos fun i _ => by omega

noncomputable def experimentMulSix (m : ℕ) : FiniteExperiment :=
  let : Nonempty (Pairing (6*m)) := Fintype.card_pos_iff.mp (card_mul_six_pos m)
  FiniteExperiment.uniform (Pairing (6*m))

theorem experimentMulSix_probability (m : ℕ) (s : Set (Pairing (6*m))) :
    (experimentMulSix m).probability (fun p => p ∈ s) = pairingFraction s := by
  let : Nonempty (Pairing (6*m)) := Fintype.card_pos_iff.mp (card_mul_six_pos m)
  exact FiniteExperiment.uniform_probability (fun p => p ∈ s)

/-- The count of balanced locally rainbow colourings divided by its uniform mean. -/
noncomputable def normalizedRainbow (m : ℕ) (p : Pairing (6*m)) : ℝ :=
  (p.balancedRainbowColourings.ncard : ℝ) /
    (experimentMulSix m).mean (fun q => (q.balancedRainbowColourings.ncard : ℝ))

theorem normalizedRainbow_zero_of_not_colourable {m : ℕ} {p : Pairing (6*m)}
    (hs : p ∈ simplePairings (6*m)) (hn : p ∉ colourablePairings (6*m)) :
    normalizedRainbow m p = 0 := by
  have hempty : p.balancedRainbowColourings = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact hn (mem_colourablePairings_of_rainbow hs hc.1)
  simp [normalizedRainbow,hempty]

/-- The first two coordinates use the actual loop and double-edge witnesses. -/
noncomputable def counts (long : ∀ m : ℕ, ℕ → Pairing (6*m) → ℕ)
    (k m : ℕ) (p : Pairing (6*m)) : PoissonCells.Cell k :=
  (p.loopEvents.ncard, p.doubleEvents.ncard, fun i => long m (i+3) p)

end Pairing

open Pairing PoissonCells

private theorem colourable_sub_simple (n : ℕ) : colourablePairings n ⊆ simplePairings n :=
  fun _ ⟨G,hG,hp⟩ => ⟨G,hG.1,hp⟩

private theorem pairingFraction_mono {n : ℕ} {s t : Set (Pairing n)} (h : s ⊆ t) :
    pairingFraction s ≤ pairingFraction t :=
  div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h) (by positivity)

private theorem as_configuration_difference (n : ℕ) :
    pairingFraction (colourablePairings n) =
      pairingFraction (simplePairings n) -
        pairingFraction (simplePairings n \ colourablePairings n) := by
  unfold pairingFraction
  rw [Set.cast_ncard_sdiff (colourable_sub_simple n) (Set.toFinite _), ← sub_div, sub_sub_cancel]

/-- The remaining probabilistic inputs for the residue-zero case of QED-E060. -/
theorem tendsto_col3Prob_mul_six_of_poisson_limits
    (long : ∀ m : ℕ, ℕ → Pairing (6*m) → ℕ)
    (hMass : ∀ k c, Tendsto (fun m => (experimentMulSix m).probability (fun p => counts long k m p = c))
      atTop (𝓝 (cellMass 2 4 (fun i => cycleRate (i+3)) k c)))
    (hTilt : ∀ k c, Tendsto
      (fun m => (experimentMulSix m).on (fun p => counts long k m p = c) (normalizedRainbow m))
      atTop (𝓝 (cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c)))
    (hSecond : ∀ C > Real.exp cycleCorrectionSum,
      ∀ᶠ m in atTop, (experimentMulSix m).mean (fun p => (normalizedRainbow m p)^2) < C) :
    Tendsto (fun m : ℕ => col3Prob (6*m)) atTop (𝓝 1) := by
  have hObs : ∀ k m (p : Pairing (6*m)),
      allowed (counts long k m p) ↔ p ∈ simplePairings (6*m) :=
    fun _ _ p => (p.mem_simplePairings_iff_no_short_cycles).symm
  have h := PoissonCells.tendsto_failure_and_event experimentMulSix (counts long) normalizedRainbow
    (fun m p => p ∈ simplePairings (6*m)) 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3))
    (by norm_num) (by norm_num) (fun i => cycleRate_nonneg (i+3))
    (r := 1/2) (by norm_num) (fun _ => cycleShift_lower (by omega)) summable_cycleCorrection_tail
    hObs hMass hTilt (by rw [cycleCorrectionSum_split]; exact hSecond)
  let U := poisson 2 0 * poisson 4 0
  have hU : 0 < U := by simp [U,poisson,Real.exp_pos]
  have hS : Tendsto (fun m => pairingFraction (simplePairings (6*m))) atTop (𝓝 U) := by
    simpa only [experimentMulSix_probability] using h.2
  have hB : Tendsto (fun m => pairingFraction (simplePairings (6*m) \ colourablePairings (6*m)))
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ h.1
    · exact .of_forall fun m => by unfold pairingFraction; positivity
    · refine .of_forall fun m => ?_
      let s : Set (Pairing (6*m)) := {p | p ∈ simplePairings (6*m) ∧ normalizedRainbow m p = 0}
      change pairingFraction _ ≤ (experimentMulSix m).probability (fun p => p ∈ s)
      rw [experimentMulSix_probability]
      exact pairingFraction_mono fun p hp => ⟨hp.1, normalizedRainbow_zero_of_not_colourable hp.1 hp.2⟩
  have hC : Tendsto (fun m => pairingFraction (colourablePairings (6*m))) atTop (𝓝 U) := by
    simpa only [as_configuration_difference, sub_zero] using hS.sub hB
  have hRatio := hC.div hS hU.ne'
  rw [div_self hU.ne'] at hRatio
  refine hRatio.congr' (.of_forall fun m => ?_)
  change pairingFraction (colourablePairings (6*m)) / pairingFraction (simplePairings (6*m)) =
    col3Prob (6*m)
  rw [col3Prob_eq_configuration_ratio]
  unfold pairingFraction
  have hc : (Fintype.card (Pairing (6*m)) : ℝ) ≠ 0 := by exact_mod_cast (card_mul_six_pos m).ne'
  exact div_div_div_cancel_right₀ hc _ _

end OpenProblems.QEDE060
