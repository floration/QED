import Mathlib.Analysis.SpecificLimits.Basic
import Solutions.QEDE060.HistogramObjective
import Solutions.QEDE060.MarkedEdgeTypes
import Solutions.QEDE060.SpectralFeasibility

/-!
# Limits for finitely many disjoint marked edges

Excluding common endpoints and a bounded collection of cycle vertices changes
the probability by a vanishing amount. The with-replacement probabilities
then give the limits for first and second rainbow moments.
-/

open Filter Finset
open scoped Topology
open QEDE060 QEDE060.DoubleRainbow

namespace OpenProblems.QEDE060.MarkedEdgeSampling

theorem tendsto_probability_coordinates {α : ℕ → Type*} [∀ n, Fintype (α n)] {j : ℕ}
    (P : ∀ n, Fin j → α n → Prop) (q : Fin j → ℝ)
    (h : ∀ i, Tendsto (fun n => (Nat.card {a // P n i a} : ℝ) / Fintype.card (α n))
      atTop (𝓝 (q i))) :
    Tendsto (fun n => probability (fun f => ∀ i, P n i (f i))) atTop (𝓝 (∏ i, q i)) := by
  simpa only [probability_coordinates] using tendsto_finsetProd univ (fun i _ => h i)

theorem tendsto_pairing_disjoint_probability {j : ℕ} {n : ℕ → ℕ}
    {p : ∀ k, Pairing (n k)} (hn : Tendsto n atTop atTop)
    {S : ∀ k, Finset (Fin (n k))} {B : ℕ} (hS : ∀ k, (S k).card ≤ B)
    {P : ∀ k, Sample j (Edge (p k)) → Prop} {q : ℝ}
    (hP : Tendsto (fun k => probability (P k)) atTop (𝓝 q)) :
    Tendsto (fun k => probability (fun f => P k f ∧ ¬Bad (Touches (S k)) ShareVertex f))
      atTop (𝓝 q) := by
  let err k := probability (P k) -
    probability (fun f => P k f ∧ ¬Bad (Touches (S k)) ShareVertex f)
  let C : ℝ := ((j * (5 * B) + j^2 * 10 : ℕ) : ℝ)
  have he (k : ℕ) : (Fintype.card (Edge (p k)) : ℝ) = (5 / 2 : ℝ) * (n k : ℝ) := by
    have h : (2 : ℝ) * (Fintype.card (Edge (p k)) : ℝ) = 5 * (n k : ℝ) := by
      exact_mod_cast twice_card_edge (p k)
    linarith
  have heTop : Tendsto (fun k => (Fintype.card (Edge (p k)) : ℝ)) atTop atTop := by
    simp_rw [he]
    exact (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun k => C / (Fintype.card (Edge (p k)) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp heTop).const_mul C
  have hp := hn.eventually (eventually_gt_atTop (0 : ℕ))
  have hbound : ∀ᶠ k in atTop, 0 ≤ err k ∧ err k ≤ C / Fintype.card (Edge (p k)) := by
    filter_upwards [hp] with k hk
    have h := pairing_probability_restriction_error_of_pos hk (p k) (S k) (P k)
    refine ⟨h.1, h.2.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [C]
    exact_mod_cast Nat.add_le_add_right
      (Nat.mul_le_mul_left j (Nat.mul_le_mul_left 5 (hS k))) (j^2 * 10)
  have herr : Tendsto err atTop (𝓝 0) :=
    squeeze_zero' (hbound.mono fun _ hk => hk.1) (hbound.mono fun _ hk => hk.2) hlim
  have hh := hP.sub herr
  simp only [sub_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun _ => by dsimp [err]; ring

/-- The probability for any fixed list of prescribed first-colour types
tends to the product of their common probabilities. -/
theorem tendsto_balanced_disjoint_types {j : ℕ} {m : ℕ → ℕ}
    {p : ∀ k, Pairing (6 * m k)} (hm : Tendsto m atTop atTop)
    {S : ∀ k, Finset (Fin (6 * m k))} {B : ℕ} (hS : ∀ k, (S k).card ≤ B)
    {c : ∀ k, Fin (6 * m k) → Fin 3} (hc : ∀ k, c k ∈ (p k).balancedRainbowColourings)
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    Tendsto (fun k => probability (fun f : Sample j (Edge (p k)) =>
      (∀ i, EdgeHasType (c k) (a i) (b i) (f i)) ∧ ¬Bad (Touches (S k)) ShareVertex f))
      atTop (𝓝 ((1 / 3 : ℝ)^j)) := by
  apply tendsto_pairing_disjoint_probability ((tendsto_id.const_mul_atTop' (by decide : 0 < (6 : ℕ))).comp hm) hS
  apply tendsto_const_nhds.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
  exact (balanced_probability_types hk (hc k) a b hab).symm

/-- For a fixed list of projected pairs in both colourings, each marginal
probability converges to (1/9) as the assigned masses approach uniformity. -/
theorem tendsto_double_disjoint_types {j : ℕ} {m : ℕ → ℕ}
    {p : ∀ k, Pairing (6 * m k)} (hm : Tendsto m atTop atTop)
    {S : ∀ k, Finset (Fin (6 * m k))} {B : ℕ} (hS : ∀ k, (S k).card ≤ B)
    {c : ∀ k, Fin (6 * m k) → ColourPair} {t : ∀ k, Fin (6 * m k) → FactorSpectrum}
    (ht : ∀ k, hasAssignedSpectra (c k) (t k) (p k))
    (hUniform : ∀ u v, tangentAdjacent u v →
      Tendsto (fun k => (assignedMass (c k) (t k) u v : ℝ)/(6 * m k : ℕ))
        atTop (𝓝 (5 / 36)))
    (a b r s : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) (hrs : ∀ i, r i ≠ s i) :
    Tendsto (fun k => probability (fun f : Sample j (Edge (p k)) =>
      (∀ i, DoubleType (c k) (a i) (b i) (r i) (s i) (f i)) ∧ ¬Bad (Touches (S k)) ShareVertex f))
      atTop (𝓝 ((1 / 9 : ℝ)^j)) := by
  apply tendsto_pairing_disjoint_probability ((tendsto_id.const_mul_atTop' (by decide : 0 < (6 : ℕ))).comp hm) hS
  have h := tendsto_probability_coordinates
    (fun k i => DoubleType (p := p k) (c k) (a i) (b i) (r i) (s i)) (fun _ => 1 / 9) ?_
  · simpa using h
  · intro i
    have hlim := ((hUniform (a i,r i) (b i,s i) ⟨hab i,hrs i⟩).add
      (hUniform (a i,s i) (b i,r i) ⟨hab i,(hrs i).symm⟩)).const_mul (2 / 5 : ℝ)
    have hval : (2 / 5 : ℝ) * (5 / 36 + 5 / 36) = 1 / 9 := by norm_num
    rw [hval] at hlim
    apply hlim.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
    have hk' : (0 : ℝ) < m k := by exact_mod_cast hk
    rw [doubleType_count (ht k) (hab i) (hrs i), card_edge_mulSix]
    push_cast
    field_simp [hk'.ne']
    ring

theorem histogram_observed_edgeMass {m : ℕ} (c : Fin (6 * m) → ColourPair)
    (t : Fin (6 * m) → FactorSpectrum) (u v : ColourPair) :
    histogramEdgeMass (LabelledHistograms.histogramOf (fun i => (c i, t i))) u v =
      assignedMass c t u v := by
  by_cases h : tangentAdjacent u v
  · rw [histogramEdgeMass, assignedMass, if_pos h, if_pos h, colourClass, sum_filter]
    exact (LabelledHistograms.sum_comp_fibreSize (fun i => (c i, t i))
      (fun l : JointLabel => if l.1 = u then spectrumCount l.2 (tangentSlot u v) else 0)).symm
  · simp [histogramEdgeMass, assignedMass, h]

theorem tendsto_uniform_assignedMass {m : ℕ → ℕ}
    {c : ∀ k, Fin (6 * m k) → ColourPair} {t : ∀ k, Fin (6 * m k) → FactorSpectrum}
    (hU : Tendsto (fun k => normalizedSpectralHistogram
      (LabelledHistograms.histogramOf (fun i => (c k i, t k i)))) atTop (𝓝 uniformSpectralArray))
    {u v : ColourPair} (huv : tangentAdjacent u v) :
    Tendsto (fun k => (assignedMass (c k) (t k) u v : ℝ)/(6 * m k : ℕ))
      atTop (𝓝 (5 / 36)) := by
  have hmass := (continuous_spectralEdgeMass u v).continuousAt.tendsto.comp hU
  have hb : spectralEdgeMass uniformSpectralArray u v = 5 / 36 := by
    rw [spectralEdgeMass, if_pos huv]
    change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) (tangentSlot u v) = _
    rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
    norm_num
  rw [hb] at hmass
  simpa only [Function.comp_def, normalizedSpectralHistogram_edgeMass,
    histogram_observed_edgeMass] using hmass

end OpenProblems.QEDE060.MarkedEdgeSampling
