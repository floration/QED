import Solutions.QEDE060.PairingCount

/-!
# Prescribed disjoint pairs

A half-edge embedding labels a collection of disjoint ordered pairs.
The exact probability of containing all the pairs is a reciprocal of
odd factors. This applies to prescribed loops, double edges and cycles.
-/

namespace OpenProblems.QEDE060

namespace PerfectPairing

variable {α : Type*} {r : ℕ}

private def toggle (x : Fin r × Bool) : Fin r × Bool :=
  (x.1, !x.2)

private theorem toggle_involutive : Function.Involutive (toggle (r := r)) := by
  rintro ⟨i,b⟩
  cases b <;> rfl

private theorem toggle_no_fixed (x : Fin r × Bool) : toggle x ≠ x := by
  rcases x with ⟨i,b⟩
  intro h
  cases b <;> simpa [toggle] using congrArg Prod.snd h

/-- Pair the specified half-edges with their opposite labels inside their range. -/
noncomputable def prescribed (e : Fin r × Bool ↪ α) : PerfectPairing (Set.range e) := by
  let f := Equiv.ofInjective e e.injective
  refine ofInvolutive (fun x => f (toggle (f.symm x))) ?_ ?_
  · intro x
    change f (toggle (f.symm (f (toggle (f.symm x))))) = x
    rw [Equiv.symm_apply_apply, toggle_involutive _, Equiv.apply_symm_apply]
  · intro x h
    apply toggle_no_fixed (f.symm x)
    simpa only [Equiv.symm_apply_apply] using congrArg f.symm h

@[simp]
private theorem prescribed_apply (e : Fin r × Bool ↪ α) (x : Fin r × Bool) :
    ((prescribed e).val ⟨e x,⟨x,rfl⟩⟩).val = e (toggle x) := by
  let f := Equiv.ofInjective e e.injective
  change (f (toggle (f.symm (f x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The involution makes one direction of each prescribed pair sufficient. -/
theorem prescribed_iff (e : Fin r × Bool ↪ α) (p : PerfectPairing α) :
    (∀ x : Set.range e, p.val x = ((prescribed e).val x).val)
      ↔ (∀ j, p.val (e (j,false)) = e (j,true)) := by
  constructor
  · intro h j
    simpa only [prescribed_apply,toggle,Bool.not_false] using h ⟨e (j,false),⟨(j,false),rfl⟩⟩
  · intro h x
    obtain ⟨x, ⟨⟨j,b⟩, rfl⟩⟩ := x
    rw [prescribed_apply]
    cases b
    · exact h j
    · change p.val (e (j,true)) = e (j,false)
      rw [← h j, p.involutive]

/-- Probability of the prescribed disjoint pairs on an arbitrary even finite set. -/
theorem prescribed_fraction [Fintype α] (e : Fin r × Bool ↪ α) {k : ℕ}
    (hα : Fintype.card α = 2 * (k + r)) :
    (Nat.card {p : PerfectPairing α // ∀ j, p.val (e (j,false)) = e (j,true)} : ℝ)
      / Nat.card (PerfectPairing α) =
      (∏ i ∈ Finset.range r, (2 * (k + i) + 1 : ℝ))⁻¹ := by
  classical
  have hrange : (Set.range e).ncard = 2 * r := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective e e.injective),
      Nat.card_eq_fintype_card]
    simp [Fintype.card_prod, mul_comm]
  have hk : (Set.range e)ᶜ.ncard = 2 * k := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, hα, hrange]
    omega
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (prescribed_iff e))]
  exact completion_fraction (prescribed e) hα hk

end PerfectPairing

namespace Pairing

/-- Exact probability of prescribed disjoint pairs in the five-regular configuration model. -/
theorem fraction_prescribed (m r : ℕ) (e : Fin r × Bool ↪ Fin (2 * m) × Fin 5)
    (hr : r ≤ 5 * m) :
    pairingFraction {p : Pairing (2 * m) | ∀ j, p.partner (e (j,false)) = e (j,true)}
      = (∏ i ∈ Finset.range r, (2 * ((5 * m - r : ℕ) + i) + 1 : ℝ))⁻¹ := by
  have hα : Fintype.card (Fin (2 * m) × Fin 5) = 2 * ((5 * m - r) + r) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  let eqv := equivPerfect (2 * m)
  let eventEquiv : {p : Pairing (2 * m) // ∀ j, p.partner (e (j,false)) = e (j,true)} ≃
      {q : PerfectPairing (Fin (2 * m) × Fin 5) // ∀ j, q.val (e (j,false)) = e (j,true)} :=
    eqv.subtypeEquiv (fun _ => Iff.rfl)
  rw [pairingFraction, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  change (Nat.card {p : Pairing (2 * m) // ∀ j, p.partner (e (j,false)) = e (j,true)} : ℝ)
    / Nat.card (Pairing (2 * m)) = _
  rw [Nat.card_congr eventEquiv, Nat.card_congr eqv]
  exact PerfectPairing.prescribed_fraction e hα

end Pairing

end OpenProblems.QEDE060
