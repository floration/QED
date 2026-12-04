import Mathlib.GroupTheory.Perm.Centralizer
import Solutions.QEDE060.Pairings

/-!
# Counting perfect pairings

A pairing of an even finite set is a permutation consisting entirely of
transpositions. The cycle-type formula counts these pairings exactly.
-/

namespace OpenProblems.QEDE060

open scoped Nat

/-- Fixed-point-free involutive permutations of a set of half-edges. -/
abbrev PerfectPairing (α : Type*) :=
  {p : Equiv.Perm α // p ^ 2 = 1 ∧ ∀ x, p x ≠ x}

namespace PerfectPairing

private theorem property_iff_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hα : Fintype.card α = 2 * k) (p : Equiv.Perm α) :
    (p ^ 2 = 1 ∧ ∀ x, p x ≠ x) ↔ p.cycleType = Multiset.replicate k 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hp, hfree⟩
    have hsupport : p.support = Finset.univ :=
      Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.mpr (hfree x)
    have htype := Equiv.Perm.cycleType_of_pow_prime_eq_one hp
    have hsum : p.cycleType.sum = 2 * k := by
      rw [p.sum_cycleType, hsupport, Finset.card_univ, hα]
    have hcard : p.cycleType.card = k := by
      rw [htype, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
      omega
    simpa only [hcard] using htype
  · intro h
    have hp : p ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr fun c hc =>
      Multiset.eq_of_mem_replicate (h ▸ hc)
    have hsupport : p.support.card = Fintype.card α := by
      rw [← p.sum_cycleType, h, hα, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm]
    have hfull : p.support = Finset.univ := Finset.eq_univ_of_card _ hsupport
    exact ⟨hp, fun x => Equiv.Perm.mem_support.mp (by simp [hfull])⟩

private theorem replicate_factorial_product (k : ℕ) :
    (∏ i ∈ (Multiset.replicate k (2 : ℕ)).toFinset,
      ((Multiset.replicate k (2 : ℕ)).count i)!) = k ! := by
  cases k with
  | zero => simp
  | succ k =>
      rw [Multiset.toFinset_replicate, if_neg (Nat.succ_ne_zero k),
        Finset.prod_singleton, Multiset.count_replicate_self]

/-- The product form of the exact count, which also records divisibility. -/
theorem card_mul_eq_factorial {α : Type*} [Fintype α] {k : ℕ}
    (hα : Fintype.card α = 2 * k) :
    Nat.card (PerfectPairing α) * (2 ^ k * k !) = (2 * k)! := by
  classical
  let m := Multiset.replicate k (2 : ℕ)
  let t : Finset (Equiv.Perm α) := Finset.univ.filter fun p => p.cycleType = m
  have hc : Nat.card (PerfectPairing α) = t.card := by
    let e : PerfectPairing α ≃ ↥t :=
      Equiv.subtypeEquivRight fun p => by
        simpa [t, m] using property_iff_cycleType hα p
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsum : m.sum = 2 * k := by simp [m, mul_comm]
  have hvalid : m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨by rw [hsum, hα], ?_⟩
    intro a ha
    obtain rfl : a = 2 := Multiset.eq_of_mem_replicate ha
    rfl
  have hp := Equiv.Perm.card_of_cycleType_mul_eq α m
  change t.card * _ = _ at hp
  rw [if_pos hvalid, ← hc, hsum, hα, Nat.sub_self, Nat.factorial_zero, one_mul] at hp
  simpa only [m, Multiset.prod_replicate, replicate_factorial_product] using hp

/-- The number of pairings of an even set of labelled half-edges. -/
theorem card_eq_factorial_div {α : Type*} [Fintype α] {k : ℕ}
    (hα : Fintype.card α = 2 * k) :
    Nat.card (PerfectPairing α) = (2 * k)! / (2 ^ k * k !) := by
  exact (Nat.div_eq_of_eq_mul_left (by positivity) (card_mul_eq_factorial hα).symm).symm

private theorem factorial_eq_oddProduct_mul (k : ℕ) :
    (2 * k)! = (∏ i ∈ Finset.range k, (2 * i + 1)) * (2 ^ k * k !) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ]
          ring
        _ = _ := by
          rw [ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
          ring

/-- The pairing count expressed as a product of successive odd integers. -/
theorem card_eq_prod_odd {α : Type*} [Fintype α] {k : ℕ}
    (hα : Fintype.card α = 2 * k) :
    Nat.card (PerfectPairing α) = ∏ i ∈ Finset.range k, (2 * i + 1) := by
  have h := (card_mul_eq_factorial hα).trans (factorial_eq_oddProduct_mul k)
  exact (mul_left_inj' (show (2 ^ k * k ! : ℕ) ≠ 0 by positivity)).mp h

variable {α : Type*}

theorem involutive (p : PerfectPairing α) : Function.Involutive p.val := by
  intro x
  have h := DFunLike.congr_fun p.property.1 x
  simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h

/-- Turn an involutive partner function into a pairing. -/
def ofInvolutive (f : α → α) (hinv : Function.Involutive f) (hfree : ∀ x, f x ≠ x) :
    PerfectPairing α :=
  ⟨⟨f, f, hinv, hinv⟩, Equiv.ext hinv, hfree⟩

private theorem eq_of_apply {p q : PerfectPairing α} (h : ∀ x, p.val x = q.val x) :
    p = q :=
  Subtype.ext (Equiv.ext h)

/-- Restrict a pairing to a subset closed under partners. -/
def restrict (p : PerfectPairing α) (s : Set α) (h : ∀ x ∈ s, p.val x ∈ s) :
    PerfectPairing s :=
  ofInvolutive (fun x => ⟨p.val x, h _ x.property⟩)
    (fun x => Subtype.ext (p.involutive x.val))
    (fun x hx => p.property.2 x.val (congrArg Subtype.val hx))

/-- Pair independently within a subset and its complement. -/
noncomputable def glue {s : Set α} (p : PerfectPairing s)
    (q : PerfectPairing (sᶜ : Set α)) : PerfectPairing α := by
  classical
  let f (x : α) : α :=
    if hx : x ∈ s then (p.val ⟨x, hx⟩).val else (q.val ⟨x, hx⟩).val
  refine ofInvolutive f ?_ ?_
  · intro x
    by_cases hx : x ∈ s
    · have hpx : (p.val ⟨x, hx⟩).val ∈ s := (p.val ⟨x, hx⟩).property
      simpa only [f, dif_pos hx, dif_pos hpx] using congrArg Subtype.val (p.involutive ⟨x, hx⟩)
    · have hqx : (q.val ⟨x, hx⟩).val ∉ s := (q.val ⟨x, hx⟩).property
      simpa only [f, dif_neg hx, dif_neg hqx] using congrArg Subtype.val (q.involutive ⟨x, hx⟩)
  · intro x heq
    by_cases hx : x ∈ s
    · exact p.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_pos hx] using heq))
    · exact q.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_neg hx] using heq))

@[simp]
theorem glue_apply_set {s : Set α} (p : PerfectPairing s) (q : PerfectPairing (sᶜ : Set α))
    (x : s) : (p.glue q).val x = (p.val x).val := by
  classical
  change (if hx : x.val ∈ s then (p.val ⟨x.val,hx⟩).val else
    (q.val ⟨x.val,hx⟩).val) = (p.val x).val
  simp only [dif_pos x.property]

@[simp]
theorem glue_apply_compl {s : Set α} (p : PerfectPairing s) (q : PerfectPairing (sᶜ : Set α))
    (x : (sᶜ : Set α)) : (p.glue q).val x = (q.val x).val := by
  classical
  change (if hx : x.val ∈ s then (p.val ⟨x.val,hx⟩).val else
    (q.val ⟨x.val,hx⟩).val) = (q.val x).val
  simp only [dif_neg x.property]

private theorem compl_closed {s : Set α} {p : PerfectPairing s} {q : PerfectPairing α}
    (h : ∀ x : s, q.val x = (p.val x).val) :
    ∀ x ∈ (sᶜ : Set α), q.val x ∈ (sᶜ : Set α) := by
  intro x hx hqx
  have hmem : q.val (q.val x) ∈ s := h ⟨q.val x, hqx⟩ ▸ (p.val ⟨q.val x, hqx⟩).property
  exact hx (q.involutive x ▸ hmem)

/-- Completing a prescribed pairing amounts to pairing its unused half-edges. -/
noncomputable def completionsEquiv {s : Set α} (p : PerfectPairing s) :
    {q : PerfectPairing α // ∀ x : s, q.val x = (p.val x).val} ≃
      PerfectPairing (sᶜ : Set α) where
  toFun q := q.val.restrict (sᶜ : Set α) (compl_closed q.property)
  invFun q := ⟨p.glue q, glue_apply_set p q⟩
  left_inv q := by
    apply Subtype.ext
    apply eq_of_apply
    intro x
    by_cases hx : x ∈ s
    · exact (glue_apply_set p _ ⟨x,hx⟩).trans (q.property ⟨x,hx⟩).symm
    · exact glue_apply_compl p _ ⟨x,hx⟩
  right_inv q := by
    apply eq_of_apply
    intro x
    apply Subtype.ext
    exact glue_apply_compl p q x

/-- Exact number of completions after fixing all pairs on a subset. -/
theorem card_completions [Fintype α] {s : Set α} (p : PerfectPairing s) {k : ℕ}
    (hk : (sᶜ : Set α).ncard = 2 * k) :
    Nat.card {q : PerfectPairing α // ∀ x : s, q.val x = (p.val x).val}
      = (2 * k)! / (2 ^ k * k !) := by
  classical
  rw [Nat.card_congr (completionsEquiv p)]
  exact card_eq_factorial_div (by
    rw [Set.fintypeCard_eq_ncard]
    exact hk)



/-- The uniform fraction of completions is the reciprocal of the last odd factors. -/
theorem completion_fraction [Fintype α] {s : Set α} (p : PerfectPairing s) {k r : ℕ}
    (hα : Fintype.card α = 2 * (k + r)) (hk : (sᶜ : Set α).ncard = 2 * k) :
    (Nat.card {q : PerfectPairing α // ∀ x : s, q.val x = (p.val x).val} : ℝ)
      / Nat.card (PerfectPairing α) =
      (∏ i ∈ Finset.range r, (2 * (k + i) + 1 : ℝ))⁻¹ := by
  classical
  have hcompl : Fintype.card (sᶜ : Set α) = 2 * k := by
    rw [Set.fintypeCard_eq_ncard]
    exact hk
  rw [Nat.card_congr (completionsEquiv p), card_eq_prod_odd hcompl, card_eq_prod_odd hα,
    Finset.prod_range_add, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  push_cast
  let a := ∏ x ∈ Finset.range k, (2 * (x : ℝ) + 1)
  have ha : a ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  change a / (a * _) = _
  rw [div_mul_eq_div_div, div_self ha, one_div]

end PerfectPairing

namespace Pairing

/-- The configuration type is the perfect-pairing type of its labelled half-edges. -/
def equivPerfect (n : ℕ) : Pairing n ≃ PerfectPairing (Fin n × Fin 5) where
  toFun p := ⟨⟨p.partner, p.partner, p.involutive, p.involutive⟩, by
    constructor
    · apply Equiv.ext
      intro a
      exact p.involutive a
    · exact p.no_fixed⟩
  invFun p := {
    partner := p.val
    involutive := fun a => by
      have h := DFunLike.congr_fun p.property.1 a
      simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
    no_fixed := p.property.2 }
  left_inv p := by cases p; rfl
  right_inv p := by
    apply Subtype.ext
    exact Equiv.ext fun _ => rfl

/-- The denominator of the uniform configuration law on an even number of vertices. -/
theorem card_even (m : ℕ) :
    Fintype.card (Pairing (2 * m)) = (10 * m)! / (2 ^ (5 * m) * (5 * m)!) := by
  have h : Fintype.card (Fin (2 * m) × Fin 5) = 2 * (5 * m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivPerfect _),
    PerfectPairing.card_eq_factorial_div h]
  rw [show 2 * (5 * m) = 10 * m by omega]

end Pairing

end OpenProblems.QEDE060
