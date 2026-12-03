import Solutions.QEDE060.PairingCount

/-!
# Pairings between labelled buckets

Assign a tag to each half-edge. The opposite tags prescribe which
half-edges can meet. A pairing compatible with these tags is exactly a
family of bijections between the two buckets of each tag pair.

This supplies the factorial matching factor in the finite colour
enumerations in Díaz et al., Lemma 3.1 and equation (4.6).
-/

namespace OpenProblems.QEDE060

open scoped Nat

namespace PerfectPairing

variable {α ι : Type*}

/-- The half-edges with a fixed oriented tag. -/
abbrev Bucket (f : α → ι ⊕ ι) (tag : ι ⊕ ι) := {x : α // f x = tag}

/-- Pairings whose two tags at any matched pair are opposite. -/
abbrev Tagged (f : α → ι ⊕ ι) :=
  {p : PerfectPairing α // ∀ x, f (p.val x) = Sum.swap (f x)}

private abbrev BucketBijections (f : α → ι ⊕ ι) :=
  ∀ i, Bucket f (.inl i) ≃ Bucket f (.inr i)

private def taggedToBijections {f : α → ι ⊕ ι} (p : Tagged f) : BucketBijections f :=
  fun i => {
    toFun x := ⟨p.val.val x, by simpa only [x.property, Sum.swap_inl] using p.property x.val⟩
    invFun x := ⟨p.val.val x, by simpa only [x.property, Sum.swap_inr] using p.property x.val⟩
    left_inv x := Subtype.ext (p.val.involutive x.val)
    right_inv x := Subtype.ext (p.val.involutive x.val) }

private def partnerFromBijections {f : α → ι ⊕ ι} (e : BucketBijections f) (x : α) : α :=
  match h : f x with
  | .inl i => (e i ⟨x,h⟩).val
  | .inr i => ((e i).symm ⟨x,h⟩).val

@[simp]
private theorem partnerFromBijections_left {f : α → ι ⊕ ι} (e : BucketBijections f) {i : ι}
    (x : Bucket f (.inl i)) : partnerFromBijections e x = (e i x).val := by
  rcases x with ⟨x,h⟩
  unfold partnerFromBijections
  split
  · rename_i j hj
    have hij := Sum.inl.inj (h.symm.trans hj)
    subst j
    rfl
  · rename_i j hj
    simp [h] at hj

@[simp]
private theorem partnerFromBijections_right {f : α → ι ⊕ ι} (e : BucketBijections f) {i : ι}
    (x : Bucket f (.inr i)) : partnerFromBijections e x = ((e i).symm x).val := by
  rcases x with ⟨x,h⟩
  unfold partnerFromBijections
  split
  · rename_i j hj
    simp [h] at hj
  · rename_i j hj
    have hij := Sum.inr.inj (h.symm.trans hj)
    subst j
    rfl

private theorem partnerFromBijections_tag {f : α → ι ⊕ ι} (e : BucketBijections f) (x : α) :
    f (partnerFromBijections e x) = Sum.swap (f x) := by
  cases h : f x with
  | inl i =>
      have he := partnerFromBijections_left e (⟨x,h⟩ : Bucket f (.inl i))
      rw [he,Sum.swap_inl]
      exact (e i ⟨x,h⟩).property
  | inr i =>
      have he := partnerFromBijections_right e (⟨x,h⟩ : Bucket f (.inr i))
      rw [he,Sum.swap_inr]
      exact ((e i).symm ⟨x,h⟩).property

private theorem partnerFromBijections_involutive {f : α → ι ⊕ ι} (e : BucketBijections f) :
    Function.Involutive (partnerFromBijections e) := by
  intro x
  cases h : f x with
  | inl i =>
      let y : Bucket f (.inl i) := ⟨x,h⟩
      change partnerFromBijections e (partnerFromBijections e y) = y.val
      rw [partnerFromBijections_left, partnerFromBijections_right, Equiv.symm_apply_apply]
  | inr i =>
      let y : Bucket f (.inr i) := ⟨x,h⟩
      change partnerFromBijections e (partnerFromBijections e y) = y.val
      rw [partnerFromBijections_right, partnerFromBijections_left, Equiv.apply_symm_apply]

private def bijectionsToTagged {f : α → ι ⊕ ι} (e : BucketBijections f) : Tagged f :=
  ⟨ofInvolutive (partnerFromBijections e) (partnerFromBijections_involutive e)
      (fun x hx => by
        have htag := partnerFromBijections_tag e x
        rw [hx] at htag
        cases h : f x <;> simp [h] at htag),
    partnerFromBijections_tag e⟩

/-- Bijections between opposite buckets uniquely determine the corresponding pairing. -/
def taggedEquivBucketBijections (f : α → ι ⊕ ι) : Tagged f ≃
    (∀ i, Bucket f (.inl i) ≃ Bucket f (.inr i)) where
  toFun := taggedToBijections
  invFun := bijectionsToTagged
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change partnerFromBijections (taggedToBijections p) x = p.val.val x
    cases h : f x with
    | inl i => exact partnerFromBijections_left (taggedToBijections p) ⟨x,h⟩
    | inr i => exact partnerFromBijections_right (taggedToBijections p) ⟨x,h⟩
  right_inv e := by
    funext i
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact partnerFromBijections_left e x

/-- The matching-balance conditions are exactly the existence conditions. -/
theorem tagged_nonempty_iff [Fintype α] (f : α → ι ⊕ ι) :
    Nonempty (Tagged f) ↔ ∀ i, Nat.card (Bucket f (.inl i)) = Nat.card (Bucket f (.inr i)) := by
  classical
  constructor
  · rintro ⟨p⟩ i
    exact Nat.card_congr (taggedEquivBucketBijections f p i)
  · intro h
    refine ⟨(taggedEquivBucketBijections f).symm (fun i => ?_)⟩
    apply Fintype.equivOfCardEq
    simpa only [← Nat.card_eq_fintype_card] using h i

/-- Each pair of equally sized opposite buckets contributes a factorial. -/
theorem card_tagged_eq_prod_factorial [Fintype α] [Fintype ι] (f : α → ι ⊕ ι)
    (sizes : ι → ℕ)
    (hleft : ∀ i, Nat.card (Bucket f (.inl i)) = sizes i)
    (hright : ∀ i, Nat.card (Bucket f (.inr i)) = sizes i) :
    Nat.card (Tagged f) = ∏ i, (sizes i)! := by
  classical
  rw [Nat.card_congr (taggedEquivBucketBijections f), Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let e : Bucket f (.inr i) ≃ Bucket f (.inl i) := Fintype.equivOfCardEq (by
    simp only [← Nat.card_eq_fintype_card, hright i, hleft i])
  rw [Fintype.card_equiv e.symm, ← Nat.card_eq_fintype_card, hleft i]

end PerfectPairing

namespace Pairing

/-- Count configuration pairings with prescribed opposite half-edge tags. -/
theorem ncard_tagged {ι : Type*} [Fintype ι] {n : ℕ} (f : Fin n × Fin 5 → ι ⊕ ι)
    (sizes : ι → ℕ)
    (hleft : ∀ i, Nat.card (PerfectPairing.Bucket f (.inl i)) = sizes i)
    (hright : ∀ i, Nat.card (PerfectPairing.Bucket f (.inr i)) = sizes i) :
    {p : Pairing n | ∀ x, f (p.partner x) = Sum.swap (f x)}.ncard =
      ∏ i, (sizes i)! := by
  let e : {p : Pairing n // ∀ x, f (p.partner x) = Sum.swap (f x)} ≃ PerfectPairing.Tagged f :=
    (equivPerfect n).subtypeEquiv (fun _ => Iff.rfl)
  rw [← Nat.card_coe_set_eq]
  change Nat.card {p : Pairing n // ∀ x, f (p.partner x) = Sum.swap (f x)} = _
  rw [Nat.card_congr e]
  exact PerfectPairing.card_tagged_eq_prod_factorial f sizes hleft hright

end Pairing

end OpenProblems.QEDE060
