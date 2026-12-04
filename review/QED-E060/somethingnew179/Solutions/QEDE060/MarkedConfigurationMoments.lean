import Solutions.QEDE060.MarkedHistogramMoment

/-!
# Moments for the marked pairing experiment

Sample the pairing uniformly, then choose the ordered marks with replacement
from all its edges. The number of edge choices is constant across pairings.
Working in this full space keeps the tilted cycle cells exactly unchanged.
-/

open Filter Finset OpenProblems.QEDE060
open scoped Topology
open MarkedEdgeSampling

namespace OpenProblems.QEDE060.MarkedConfiguration

open _root_.QEDE060 _root_.QEDE060.DoubleRainbow

abbrev Configuration (m j : ℕ) := Σ p : Pairing (6*m), Sample j (Edge p)

private theorem edge_card_pos {m : ℕ} (hm : 0 < m) (p : Pairing (6*m)) :
    0 < Fintype.card (Edge p) := by rw [card_edge_mulSix]; omega

private theorem average_const {m j : ℕ} (hm : 0 < m) (p : Pairing (6*m)) (r : ℝ) :
    (∑ _f : Sample j (Edge p), r) / (Fintype.card (Edge p) : ℝ)^j = r := by
  have hp : (0 : ℝ) < Fintype.card (Edge p) := by exact_mod_cast edge_card_pos hm p
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_pi_const, Nat.cast_pow]
  field_simp [hp.ne']

noncomputable abbrev experiment {m : ℕ} (hm : 0 < m) (j : ℕ) : FiniteExperiment where
  Outcome := Configuration m j
  mass z := (Pairing.experimentMulSix m).mass z.1 / (Fintype.card (Edge z.1) : ℝ)^j
  mass_nonneg z := div_nonneg ((Pairing.experimentMulSix m).mass_nonneg _) (by positivity)
  sum_mass := by
    rw [Fintype.sum_sigma]
    have hp (p : Pairing (6*m)) :
        (∑ _f : Sample j (Edge p),
          (Pairing.experimentMulSix m).mass p / (Fintype.card (Edge p) : ℝ)^j) =
            (Pairing.experimentMulSix m).mass p := by
      rw [← sum_div]
      exact average_const hm p _
    simp only [hp]
    exact (Pairing.experimentMulSix m).sum_mass


theorem card_configuration (m j : ℕ) :
    Fintype.card (Configuration m j) = Fintype.card (Pairing (6*m)) * (15*m)^j := by
  rw [Fintype.card_sigma]
  simp [card_edge_mulSix, Nat.mul_comm]

/-- Every with-replacement marked outcome has the same mass. -/
theorem experiment_mass_eq_uniform {m j : ℕ} (hm : 0 < m) (z : Configuration m j) :
    (experiment hm j).mass z = (Fintype.card (Configuration m j) : ℝ)⁻¹ := by
  change (Fintype.card (Pairing (6*m)) : ℝ)⁻¹ / (Fintype.card (Edge z.1) : ℝ)^j = _
  rw [card_edge_mulSix, card_configuration]
  push_cast
  ring

theorem experiment_probability_eq_fraction {m j : ℕ} (hm : 0 < m) (P : Configuration m j → Prop) :
    (experiment hm j).probability P =
      ({z : Configuration m j | P z}.ncard : ℝ) / Fintype.card (Configuration m j) := by
  classical
  unfold FiniteExperiment.probability FiniteExperiment.on FiniteExperiment.mean
  have he : {z : Configuration m j | P z}.toFinset = (univ : Finset (Configuration m j)).filter P := by
    ext z
    simp
  rw [Set.ncard_eq_toFinset_card', he, div_eq_mul_inv]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  calc
    _ = ∑ z ∈ univ.filter P, (Fintype.card (Configuration m j) : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun z _ => experiment_mass_eq_uniform hm z
    _ = _ := by simp [sum_const, nsmul_eq_mul]

/-- Average over marks first, then over pairings. -/
theorem mean_fibres {m j : ℕ} (hm : 0 < m) (F : Configuration m j → ℝ) :
    (experiment hm j).mean F =
      (Pairing.experimentMulSix m).mean (fun p =>
        (∑ f : Sample j (Edge p), F ⟨p,f⟩) / (Fintype.card (Edge p) : ℝ)^j) := by
  unfold FiniteExperiment.mean experiment
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ f : Sample j (Edge p),
    ((Pairing.experimentMulSix m).mass p / (Fintype.card (Edge p) : ℝ)^j) * F ⟨p,f⟩) =
     (Pairing.experimentMulSix m).mass p *
        ((∑ f : Sample j (Edge p), F ⟨p,f⟩) / (Fintype.card (Edge p) : ℝ)^j)
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  ring

def markedRainbow {m j : ℕ} (a b : Fin j → Fin 3) (z : Configuration m j) :
    Set z.1.balancedRainbowColourings :=
  {c | ∀ i, EdgeHasType c.val (a i) (b i) (z.2 i)}

noncomputable def markedCount {m j : ℕ} (a b : Fin j → Fin 3) (z : Configuration m j) : ℕ :=
  (markedRainbow a b z).ncard

private theorem first_average {m j : ℕ} (hm : 0 < m) (p : Pairing (6*m))
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    (∑ f : Sample j (Edge p), (markedCount a b ⟨p,f⟩ : ℝ)) / (Fintype.card (Edge p) : ℝ)^j =
      (1 / 3 : ℝ)^j * p.balancedRainbowColourings.ncard := by
  classical
  have h := Pairing.sum_ncard_comm
    (fun (f : Sample j (Edge p)) (c : p.balancedRainbowColourings) =>
      ∀ i, EdgeHasType c.val (a i) (b i) (f i))
  change (∑ f : Sample j (Edge p), (markedCount a b ⟨p,f⟩ : ℝ)) = _ at h
  rw [h, sum_div]
  have he (c : p.balancedRainbowColourings) :
      ({f : Sample j (Edge p) | ∀ i, EdgeHasType c.val (a i) (b i) (f i)}.ncard : ℝ) /
        (Fintype.card (Edge p) : ℝ)^j = (1 / 3 : ℝ)^j := by
    rw [← Nat.card_coe_set_eq]
    exact balanced_probability_types hm c.property a b hab
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card (α := ↥p.balancedRainbowColourings), Nat.card_coe_set_eq]
  ring

/-- Every statistic of the pairing has the same mark-independent first
weight, multiplied by ((1/3)^j). -/
theorem mean_markedCount_mul {m j : ℕ} (hm : 0 < m)
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) (w : Pairing (6*m) → ℝ) :
    (experiment hm j).mean (fun z => w z.1 * (markedCount a b z : ℝ)) =
      (1 / 3 : ℝ)^j *
        (Pairing.experimentMulSix m).mean (fun p => w p * (p.balancedRainbowColourings.ncard : ℝ)) := by
  rw [mean_fibres]
  unfold FiniteExperiment.mean
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (Pairing.experimentMulSix m).mass p *
      ((∑ f : Sample j (Edge p), w p * (markedCount a b ⟨p,f⟩ : ℝ)) /
        (Fintype.card (Edge p) : ℝ)^j) = _
  rw [← mul_sum, mul_div_assoc, first_average hm p a b hab]
  ring

noncomputable def normalizedMarked {m j : ℕ} (_hm : 0 < m) (a b : Fin j → Fin 3)
    (z : Configuration m j) : ℝ :=
  (markedCount a b z : ℝ) / ((1 / 3 : ℝ)^j * SecondMomentConstants.firstMoment m)

theorem probability_pullback {m j : ℕ} (hm : 0 < m) (C : Pairing (6*m) → Prop) :
    (experiment hm j).probability (fun z => C z.1) =
      (Pairing.experimentMulSix m).probability C := by
  classical
  unfold FiniteExperiment.probability FiniteExperiment.on
  rw [mean_fibres]
  apply congrArg ((Pairing.experimentMulSix m).mean)
  funext p
  change (∑ _f : Sample j (Edge p), (if C p then 1 else 0 : ℝ)) /
    (Fintype.card (Edge p) : ℝ)^j = _
  exact average_const hm p _

theorem on_normalizedMarked_pullback {m j : ℕ} (hm : 0 < m)
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) (C : Pairing (6*m) → Prop) :
    (experiment hm j).on (fun z => C z.1) (normalizedMarked hm a b) =
      (Pairing.experimentMulSix m).on C (Pairing.normalizedRainbow m) := by
  classical
  let w (p : Pairing (6*m)) : ℝ := if C p then 1 else 0
  have hw (z : Configuration m j) :
      (if C z.1 then normalizedMarked hm a b z else 0) =
        (w z.1 * (markedCount a b z : ℝ)) / ((1 / 3 : ℝ)^j * SecondMomentConstants.firstMoment m) := by
    by_cases hz : C z.1 <;> simp [hz,w,normalizedMarked]
  unfold FiniteExperiment.on
  simp_rw [hw]
  rw [show (experiment hm j).mean (fun z => w z.1 * (markedCount a b z : ℝ) /
    ((1 / 3 : ℝ)^j * SecondMomentConstants.firstMoment m)) =
      (experiment hm j).mean (fun z => w z.1 * (markedCount a b z : ℝ)) /
        ((1 / 3 : ℝ)^j * SecondMomentConstants.firstMoment m) from by
          unfold FiniteExperiment.mean
          simp only [sum_div, mul_div_assoc]]
  rw [mean_markedCount_mul hm a b hab, mul_div_mul_left _ _ (by positivity : (1 / 3 : ℝ)^j ≠ 0)]
  unfold FiniteExperiment.mean
  rw [sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : C p <;> simp [hp, w, Pairing.normalizedRainbow, SecondMomentConstants.firstMoment, mul_div_assoc]

private theorem markedCount_sq {m j : ℕ} (p : Pairing (6*m)) (f : Sample j (Edge p))
    (a b : Fin j → Fin 3) :
    markedCount a b ⟨p,f⟩ ^ 2 =
      {c : (p.balancedRainbowColourings × p.balancedRainbowColourings : Type) |
        ∀ i, EdgeHasType c.1.val (a i) (b i) (f i) ∧ EdgeHasType c.2.val (a i) (b i) (f i)}.ncard := by
  classical
  let e : (markedRainbow a b (⟨p,f⟩ : Configuration m j) × markedRainbow a b (⟨p,f⟩ : Configuration m j) : Type) ≃
      {c : (p.balancedRainbowColourings × p.balancedRainbowColourings : Type) |
        ∀ i, EdgeHasType c.1.val (a i) (b i) (f i) ∧ EdgeHasType c.2.val (a i) (b i) (f i)} :=
    ⟨fun z => ⟨(z.1.val,z.2.val), fun i => ⟨z.1.property i,z.2.property i⟩⟩,
      fun z => (⟨z.val.1,fun i => (z.property i).1⟩,⟨z.val.2,fun i => (z.property i).2⟩),
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  simpa only [markedCount, pow_two] using h

open Classical in
private theorem second_average {m j : ℕ} (p : Pairing (6*m)) (a b : Fin j → Fin 3) :
    (∑ f : Sample j (Edge p), (markedCount a b ⟨p,f⟩ : ℝ)^2) /
      (Fintype.card (Edge p) : ℝ)^j =
        ∑ c : (p.balancedRainbowColourings × p.balancedRainbowColourings : Type),
          probability (fun f : Sample j (Edge p) => ∀ i,
            DoubleType (fun v => (c.1.val v,c.2.val v)) (a i) (b i) (a i) (b i) (f i)) := by
  classical
  simp_rw [← Nat.cast_pow, markedCount_sq]
  have h := Pairing.sum_ncard_comm (fun (f : Sample j (Edge p))
      (c : (p.balancedRainbowColourings × p.balancedRainbowColourings : Type)) =>
    ∀ i, EdgeHasType c.1.val (a i) (b i) (f i) ∧ EdgeHasType c.2.val (a i) (b i) (f i))
  rw [h, sum_div]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Nat.card_coe_set_eq, Nat.cast_pow]
  rfl

theorem mean_marked_second_eq_histogram {m j : ℕ} (hm : 0 < m) (a b : Fin j → Fin 3)
    (hab : ∀ i, a i ≠ b i) :
    (experiment hm j).mean (fun z => (markedCount a b z : ℝ)^2) =
      markedScaledHistogramSum a b m *
        (secondMomentExponentialScale m / SecondMomentConstants.pairingCount m) := by
  classical
  rw [mean_fibres]
  let F (z : Σ p : Pairing (6*m), (p.balancedRainbowColourings × p.balancedRainbowColourings : Type)) : ℝ :=
    probability (fun f : Sample j (Edge z.1) => ∀ i,
      DoubleType (fun v => (z.2.1.val v,z.2.2.val v)) (a i) (b i) (a i) (b i) (f i))
  let W (h : JointHistogram m) := markedFactor a b (normalizedSpectralHistogram h)
  let c := (SecondMomentConstants.pairingCount m)⁻¹
  change (∑ p : Pairing (6*m), c *
    ((∑ f : Sample j (Edge p), (markedCount a b ⟨p,f⟩ : ℝ)^2) / (Fintype.card (Edge p) : ℝ)^j)) = _
  simp_rw [second_average]
  change (∑ p : Pairing (6*m), c * ∑ d : (p.balancedRainbowColourings × p.balancedRainbowColourings : Type),
    F ⟨p,d⟩) = _
  rw [← Finset.mul_sum, ← Fintype.sum_sigma,
    ← (labelledJointPairingEquiv m).sum_comp]
  have hF (z : Σ f : Fin (6*m) → JointLabel, {p : Pairing (6*m) // labelledJointPairing f p}) :
      F (labelledJointPairingEquiv m z) = W (LabelledHistograms.histogramOf z.1) :=
    probability_double_eq_markedFactor hm z.2.property.2 a b hab
  simp only [hF, Fintype.sum_sigma, sum_labelledJointPairings_histogram_weight]
  unfold markedScaledHistogramSum scaledHistogramWeight
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  have hn : secondMomentExponentialScale m ≠ 0 := (Real.exp_pos _).ne'
  unfold c W
  field_simp [hn]

end OpenProblems.QEDE060.MarkedConfiguration
