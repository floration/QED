import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling a fixed list of marks in a finite population

Sampling with replacement makes the prescribed types independent. A uniform
bound on the number of conflicting choices then bounds the absolute error
from keeping only disjoint samples that avoid a fixed forbidden set.
-/

open Finset

namespace OpenProblems.QEDE060.MarkedEdgeSampling

variable {α β : Type*} [Fintype α]

abbrev Sample (j : ℕ) (α : Type*) := Fin j → α

noncomputable def sampleSet {j : ℕ} (P : Sample j α → Prop) : Finset (Sample j α) := by
  classical
  exact univ.filter P

noncomputable def sampleCount {j : ℕ} (P : Sample j α → Prop) : ℕ :=
  Nat.card {f // P f}

private theorem mem_sampleSet {j : ℕ} {P : Sample j α → Prop} {f : Sample j α} :
    f ∈ sampleSet P ↔ P f := by
  classical
  simp [sampleSet]

private theorem sampleSet_card {j : ℕ} (P : Sample j α → Prop) :
    (sampleSet P).card = sampleCount P := by
  classical
  rw [sampleCount, Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ fun _ => mem_sampleSet).symm

/-- Count a cylinder by recording the erased coordinate as an admissible
choice over the vector with that coordinate replaced by a free value. -/
private theorem cylinder_count_mul_le {j : ℕ} (k : Fin j) (R : Sample j α → α → Prop)
    (stable : ∀ f a b, R (Function.update f k a) b ↔ R f b)
    {d : ℕ} (bound : ∀ f, Nat.card {a // R f a} ≤ d) :
    sampleCount (fun f => R f (f k)) * Fintype.card α ≤ d * (Fintype.card α)^j := by
  classical
  let encode : {f : Sample j α // R f (f k)} × α → Σ f : Sample j α, {a // R f a} :=
    fun z => ⟨Function.update z.1.val k z.2, ⟨z.1.val k, (stable _ _ _).mpr z.1.property⟩⟩
  have he : Function.Injective encode := by
    rintro ⟨f, a⟩ ⟨g, b⟩ h
    have hu : Function.update f.val k a = Function.update g.val k b := congrArg Sigma.fst h
    have hk : f.val k = g.val k := congrArg (fun z => z.2.val) h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i = k
      · subst i
        exact hk
      · simpa only [Function.update_of_ne hi] using congrFun hu i
    · simpa using congrFun hu k
  have hcard := Fintype.card_le_of_injective encode he
  rw [Fintype.card_prod, Fintype.card_sigma] at hcard
  simp only [← Nat.card_eq_fintype_card] at hcard
  rw [Nat.card_eq_fintype_card (α := α)] at hcard
  calc
    _ ≤ ∑ f : Sample j α, Nat.card {a // R f a} := hcard
    _ ≤ ∑ _f : Sample j α, d := sum_le_sum fun f _ => bound f
    _ = _ := by simp [Nat.mul_comm]

/-- At least one edge or pair of edges violates the selection conditions. -/
def Bad {j : ℕ} (forbidden : α → Prop) (conflicts : α → α → Prop)
    (f : Sample j α) : Prop :=
  (∃ i, forbidden (f i)) ∨ ∃ i k, i ≠ k ∧ conflicts (f i) (f k)

/-- Cardinal form of the union bound. It also covers empty samples and
populations without divisions or subtraction of exponents. -/
theorem bad_count_mul_le {j : ℕ} (forbidden : α → Prop) (conflicts : α → α → Prop)
    {F D : ℕ} (hF : Nat.card {a // forbidden a} ≤ F)
    (hD : ∀ a, Nat.card {b // conflicts a b} ≤ D) :
    sampleCount (Bad (j := j) forbidden conflicts) * Fintype.card α ≤
      (j * F + j^2 * D) * (Fintype.card α)^j := by
  classical
  let B : Fin j ⊕ (Fin j × Fin j) → Finset (Sample j α) :=
    Sum.elim (fun i => sampleSet (fun f => forbidden (f i)))
      (fun z => sampleSet (fun f => z.1 ≠ z.2 ∧ conflicts (f z.1) (f z.2)))
  let C : Fin j ⊕ (Fin j × Fin j) → ℕ := Sum.elim (fun _ => F) (fun _ => D)
  have hsub : sampleSet (Bad (j := j) forbidden conflicts) ⊆ univ.biUnion B := by
    intro f hf
    rcases mem_sampleSet.mp hf with ⟨i, hi⟩ | ⟨i, k, hk, h⟩
    · exact mem_biUnion.mpr ⟨Sum.inl i, mem_univ _, mem_sampleSet.mpr hi⟩
    · exact mem_biUnion.mpr ⟨Sum.inr (i, k), mem_univ _, mem_sampleSet.mpr ⟨hk, h⟩⟩
  have hB (z : Fin j ⊕ (Fin j × Fin j)) :
      (B z).card * Fintype.card α ≤ C z * (Fintype.card α)^j := by
    cases z with
    | inl i =>
      change (sampleSet (fun f => forbidden (f i))).card * Fintype.card α ≤ _
      rw [sampleSet_card]
      exact cylinder_count_mul_le i (fun _ a => forbidden a) (fun _ _ _ => Iff.rfl) (fun _ => hF)
    | inr z =>
      rcases z with ⟨i,k⟩
      change (sampleSet (fun f => i ≠ k ∧ conflicts (f i) (f k))).card * Fintype.card α ≤ _
      by_cases hk : i = k
      · simp [sampleSet, hk]
      · have heq : (fun f : Sample j α => i ≠ k ∧ conflicts (f i) (f k)) =
            (fun f : Sample j α => conflicts (f i) (f k)) :=
          funext fun _ => propext (by simp [hk])
        rw [sampleSet_card, heq]
        exact cylinder_count_mul_le k (fun f a => conflicts (f i) a)
          (fun f a b => by rw [Function.update_of_ne hk]) (fun f => hD (f i))
  have hbad : sampleCount (Bad (j := j) forbidden conflicts) ≤ ∑ z, (B z).card := by
    rw [← sampleSet_card]
    exact (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ (∑ z, (B z).card) * Fintype.card α := Nat.mul_le_mul_right _ hbad
    _ = ∑ z, (B z).card * Fintype.card α := sum_mul ..
    _ ≤ ∑ z, C z * (Fintype.card α)^j := sum_le_sum fun z _ => hB z
    _ = _ := by
      rw [← sum_mul, Fintype.sum_sum_type]
      simp [C, Fintype.card_prod, Fintype.card_fin, pow_two]

noncomputable def probability {j : ℕ} (P : Sample j α → Prop) : ℝ :=
  (sampleCount P : ℝ) / (Fintype.card α : ℝ)^j

/-- Unconditional sampling probability lost when an arbitrary event is
restricted to admissible samples. The event may prescribe types. -/
theorem probability_restriction_error {j : ℕ} (P : Sample j α → Prop)
    (forbidden : α → Prop) (conflicts : α → α → Prop) (hα : 0 < Fintype.card α)
    {F D : ℕ} (hF : Nat.card {a // forbidden a} ≤ F)
    (hD : ∀ a, Nat.card {b // conflicts a b} ≤ D) :
    let err := probability P - probability (fun f => P f ∧ ¬Bad forbidden conflicts f)
    0 ≤ err ∧ err ≤ ((j * F + j^2 * D : ℕ) : ℝ) / Fintype.card α := by
  classical
  let S := sampleSet P
  let T := sampleSet (fun f => P f ∧ ¬Bad forbidden conflicts f)
  let B := sampleSet (Bad (j := j) forbidden conflicts)
  have hTS : T ⊆ S := fun _ h => mem_sampleSet.mpr (mem_sampleSet.mp h).1
  have hTB : S \ T ⊆ B := by
    intro f hf
    rcases mem_sdiff.mp hf with ⟨hS, hT⟩
    exact mem_sampleSet.mpr (by
      by_contra hb
      exact hT (mem_sampleSet.mpr ⟨mem_sampleSet.mp hS, hb⟩))
  have hst : T.card ≤ S.card := card_le_card hTS
  have hdiff : S.card - T.card ≤ B.card :=
    (card_sdiff_of_subset hTS).symm.trans_le (card_le_card hTB)
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  have hpow : 0 < (Fintype.card α : ℝ)^j := pow_pos hp _
  have hb : (B.card : ℝ) * (Fintype.card α : ℝ) ≤
      ((j * F + j^2 * D : ℕ) : ℝ) * (Fintype.card α : ℝ)^j := by
    rw [show B.card = sampleCount (Bad (j := j) forbidden conflicts) from sampleSet_card _]
    exact_mod_cast bad_count_mul_le forbidden conflicts hF hD
  have hnum : (S.card : ℝ) - T.card ≤ B.card := by
    rw [← Nat.cast_sub hst]
    exact_mod_cast hdiff
  change 0 ≤ probability P - probability _ ∧ probability P - probability _ ≤ _
  simp only [probability, ← sampleSet_card]
  change 0 ≤ (S.card : ℝ) / _ - (T.card : ℝ) / _ ∧
    (S.card : ℝ) / _ - (T.card : ℝ) / _ ≤ _
  rw [← sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)) hpow.le, ?_⟩
  apply (div_le_div_iff₀ hpow hp).2
  exact (mul_le_mul_of_nonneg_right hnum hp.le).trans hb

/-- The probability of independent coordinate-wise requirements. -/
theorem probability_coordinates {j : ℕ} (P : Fin j → α → Prop) :
    probability (fun f => ∀ i, P i (f i)) =
      ∏ i : Fin j, (Nat.card {a // P i a} : ℝ) / Fintype.card α := by
  classical
  let e : {f : Sample j α // ∀ i, P i (f i)} ≃ (∀ i : Fin j, {a : α // P i a}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [probability, sampleCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi,
    Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Nat.card_eq_fintype_card]

/-- The expected independence of types under sampling with replacement. -/
theorem probability_types {j : ℕ} (tag : α → β) (desired : Fin j → β) :
    probability (fun f => ∀ i, tag (f i) = desired i) =
      ∏ i : Fin j, (Nat.card {a // tag a = desired i} : ℝ) / Fintype.card α :=
  probability_coordinates (fun i a => tag a = desired i)


/-- With replacement, the mean of a product of marked weights is the
product of their individual means. -/
theorem average_prod_weights {j : ℕ} (w : Fin j → α → ℝ) :
    (∑ f : Sample j α, ∏ i, w i (f i)) / (Fintype.card α : ℝ)^j =
      ∏ i : Fin j, (∑ a : α, w i a) / Fintype.card α := by
  rw [← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

noncomputable def averageOn {j : ℕ} (w : Sample j α → ℝ) (P : Sample j α → Prop) : ℝ :=
  (∑ f ∈ sampleSet P, w f) / (Fintype.card α : ℝ)^j

/-- The probability error also controls a bounded marked weight, with
normalization by the full population of ordered choices. -/
theorem average_restriction_abs_error {j : ℕ} (w : Sample j α → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ f, |w f| ≤ C) (P : Sample j α → Prop)
    (forbidden : α → Prop) (conflicts : α → α → Prop) (hα : 0 < Fintype.card α)
    {F D : ℕ} (hF : Nat.card {a // forbidden a} ≤ F)
    (hD : ∀ a, Nat.card {b // conflicts a b} ≤ D) :
    |averageOn w P - averageOn w (fun f => P f ∧ ¬Bad forbidden conflicts f)| ≤
      C * (((j * F + j^2 * D : ℕ) : ℝ) / Fintype.card α) := by
  classical
  let S := sampleSet P
  let T := sampleSet (fun f => P f ∧ ¬Bad forbidden conflicts f)
  let d := (Fintype.card α : ℝ)^j
  have hd : 0 < d := pow_pos (by exact_mod_cast hα) j
  have hTS : T ⊆ S := fun _ h => mem_sampleSet.mpr (mem_sampleSet.mp h).1
  have hsum : ∑ f ∈ S, w f - ∑ f ∈ T, w f = ∑ f ∈ S \ T, w f :=
    (eq_sub_of_add_eq (sum_sdiff hTS)).symm
  have hprob :
      ((S \ T).card : ℝ) / d =
        probability P - probability (fun f => P f ∧ ¬Bad forbidden conflicts f) := by
    rw [card_sdiff_of_subset hTS, Nat.cast_sub (card_le_card hTS)]
    simp only [probability, ← sampleSet_card]
    exact sub_div ..
  change |(∑ f ∈ S, w f) / d - (∑ f ∈ T, w f) / d| ≤ _
  rw [← sub_div, hsum, abs_div, abs_of_pos hd]
  calc
    _ ≤ (∑ f ∈ S \ T, |w f|) / d :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs w _) hd.le
    _ ≤ (∑ _f ∈ S \ T, C) / d :=
      div_le_div_of_nonneg_right (sum_le_sum fun f _ => hw f) hd.le
    _ = C * (((S \ T).card : ℝ) / d) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [hprob]
      exact mul_le_mul_of_nonneg_left (probability_restriction_error P forbidden conflicts hα hF hD).2 hC

end OpenProblems.QEDE060.MarkedEdgeSampling
