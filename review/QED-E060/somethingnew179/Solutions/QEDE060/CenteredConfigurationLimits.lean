import Solutions.QEDE060.CentralEdgeConditioning
import Solutions.QEDE060.EvenConfigurationLimits

/-!
# Unconditioning the central edges

A vanishing probability of simple, non-colourable configurations with the
prescribed central edges gives the same conclusion for all configurations.
The positive simplicity limit then gives the limit for simple graphs.
-/

open Filter
open scoped Topology

namespace OpenProblems.QEDE060

open CentralEdgeConditioning

/-- The simple configurations that fail to admit a proper 3-colouring. -/
def badSimple (n : ℕ) : Set (Pairing n) := simplePairings n \ colourablePairings n

private theorem badSimple_invariant (n : ℕ) : Invariant (badSimple n) :=
  fun σ τ p => and_congr (simple_invariant n σ τ p) (not_congr (colourable_invariant n σ τ p))

private theorem badSimple_fraction_nonneg (n : ℕ) : 0 ≤ pairingFraction (badSimple n) := by
  unfold pairingFraction
  positivity

private theorem labelledCount_pos_even {k j : ℕ} (a : Labels (2*k) j) : 0 < labelledCount Set.univ a := by
  classical
  have hj : 2*j ≤ 2*k := by
    have h := Fintype.card_le_of_injective (fun i => (a.val i).1) a.property
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  let e : Fin j × Bool ↪ Fin (2*k) × Fin 5 :=
    ⟨a.val, fun _ _ h => a.property (congrArg Prod.fst h)⟩
  have h := Pairing.fraction_prescribed k j e (by omega)
  have hpos : 0 < pairingFraction {p : Pairing (2*k) | Contains a p} := by
    change 0 < pairingFraction {p : Pairing (2*k) | ∀ i, p.partner (e (i,false)) = e (i,true)}
    rw [h]
    apply inv_pos.mpr
    exact Finset.prod_pos fun _ _ => by positivity
  by_contra! h0
  have he : labelledCount Set.univ a = {p : Pairing (2*k) | Contains a p}.ncard := by
    rw [labelledCount, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp)
  unfold pairingFraction at hpos
  rw [← he, Nat.eq_zero_of_le_zero h0] at hpos
  simp at hpos

/-- Central edge conditioning can be dropped along any sequence of even orders
with a fixed number of prescribed, vertex-disjoint edges. -/
theorem tendsto_col3Prob_of_centered {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {j : ℕ}
    (a : ∀ m, Labels (2 * k m) j)
    (hb : Tendsto (fun m => centeredFraction (a m) (badSimple (2 * k m))) atTop (𝓝 0)) :
    Tendsto (fun m => col3Prob (2 * k m)) atTop (𝓝 1) := by
  have hK : Tendsto (fun m => (2 * k m : ℕ)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by decide : (0 : ℕ) < 2)).comp hk
  have herror : Tendsto (fun m => (20 * (j : ℝ)^2) / (5 * ((2 * k m : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (20 * (j : ℝ)^2 / 5)).comp hK
    apply h.congr'
    exact .of_forall fun m => div_div _ _ _
  have he := herror.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN := hK.eventually (eventually_gt_atTop 0)
  have hBad : Tendsto (fun m => pairingFraction (badSimple (2 * k m))) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun m => badSimple_fraction_nonneg _) _ (by simpa using hb.const_mul (2 : ℝ))
    filter_upwards [he, hN] with m he' hN'
    have h := fraction_le_centered (a m) (badSimple_invariant _) (fun _ hp => hp.1) hN'
      (labelledCount_pos_even (a m))
    rw [Nat.card_eq_fintype_card] at h
    change (1 - 20 * (j : ℝ)^2 / (5 * ((2 * k m : ℕ) : ℝ))) * pairingFraction (badSimple (2 * k m)) ≤ _ at h
    have hHalf : (1 / 2 : ℝ) ≤ 1 - 20 * (j : ℝ)^2 / (5 * ((2 * k m : ℕ) : ℝ)) := by linarith
    have hBound := (mul_le_mul_of_nonneg_right hHalf (badSimple_fraction_nonneg (2 * k m))).trans h
    change pairingFraction (badSimple (2 * k m)) ≤ 2 * centeredFraction (a m) (badSimple (2 * k m))
    linarith
  have hSimple := tendsto_pairingFraction_simple_even.comp hk
  let u := Real.exp (-6)
  have hu : 0 < u := Real.exp_pos _
  have hc : ∀ n : ℕ, pairingFraction (colourablePairings n) =
      pairingFraction (simplePairings n) - pairingFraction (badSimple n) := by
    intro n
    have hsub : colourablePairings n ⊆ simplePairings n :=
      fun _ ⟨G, hG, hp⟩ => ⟨G, hG.1, hp⟩
    unfold pairingFraction badSimple
    rw [Set.cast_ncard_sdiff hsub (Set.toFinite _), ← sub_div, sub_sub_cancel]
  have hGood : Tendsto (fun m => pairingFraction (colourablePairings (2 * k m))) atTop (𝓝 u) := by
    simpa only [hc, sub_zero, Function.comp_apply] using hSimple.sub hBad
  have hRatio := hGood.div hSimple hu.ne'
  change Tendsto (fun m => pairingFraction (colourablePairings (2 * k m)) /
    pairingFraction (simplePairings (2 * k m))) atTop (𝓝 (u / u)) at hRatio
  rw [div_self hu.ne'] at hRatio
  refine hRatio.congr' (.of_forall fun m => ?_)
  change pairingFraction (colourablePairings (2 * k m)) / pairingFraction (simplePairings (2 * k m)) =
    col3Prob (2 * k m)
  rw [col3Prob_eq_configuration_ratio, pairingFraction, pairingFraction]
  exact div_div_div_cancel_right₀ (by
    have hp : 0 < Fintype.card (Pairing (2 * k m)) := card_even_pos (k m)
    exact_mod_cast hp.ne') _ _

theorem tendsto_col3Prob_of_centered_even {n k : ℕ → ℕ} (hn : ∀ m, n m = 2 * k m)
    (hk : Tendsto k atTop atTop) {j : ℕ} (a : ∀ m, Labels (n m) j)
    (hb : Tendsto (fun m => centeredFraction (a m) (badSimple (n m))) atTop (𝓝 0)) :
    Tendsto (fun m => col3Prob (n m)) atTop (𝓝 1) := by
  have h : n = fun m => 2 * k m := funext hn
  subst n
  exact tendsto_col3Prob_of_centered hk a hb

end OpenProblems.QEDE060
