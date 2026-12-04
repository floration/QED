import Solutions.QEDE060.PairingBuckets

/-!
# Tagged matchings with prescribed pairs

When the prescribed pairs already have opposite tags, restrict to their
complement. The remaining pairing is counted by the factorial of each
remaining bucket size.
-/

namespace OpenProblems.QEDE060.PerfectPairing

open scoped Nat

variable {α ι : Type*} {s : Set α}

/-- A tagged pairing that extends an assigned pairing of the used slots. -/
abbrev TaggedCompletions (f : α → ι ⊕ ι) (p : PerfectPairing s) :=
  {q : Tagged f // ∀ x : s, q.val.val x = (p.val x).val}

/-- Matching on the remaining slots is independent of the prescribed pairs. -/
noncomputable def taggedCompletionsEquiv (f : α → ι ⊕ ι) (p : PerfectPairing s)
    (hp : ∀ x : s, f (p.val x).val = (f x.val).swap) :
    TaggedCompletions f p ≃ Tagged (fun x : (sᶜ : Set α) => f x.val) := by
  let reorder : TaggedCompletions f p ≃
      {q : {q : PerfectPairing α // ∀ x : s, q.val x = (p.val x).val} //
        ∀ x, f (q.val.val x) = (f x).swap} :=
    ⟨fun q => ⟨⟨q.val.val,q.property⟩,q.val.property⟩,
      fun q => ⟨⟨q.val.val,q.property⟩,q.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  refine reorder.trans ((completionsEquiv p).subtypeEquiv (fun q => ?_))
  constructor
  · intro h x
    exact h x.val
  · intro h x
    by_cases hx : x ∈ s
    · have hq := q.property ⟨x,hx⟩
      change q.val.val x = (p.val ⟨x,hx⟩).val at hq
      rw [hq]
      exact hp ⟨x,hx⟩
    · exact h ⟨x,hx⟩

private noncomputable def bucketPartition (f : α → ι ⊕ ι) (i : ι ⊕ ι) :
    Bucket f i ≃ Bucket (fun x : s => f x.val) i ⊕ Bucket (fun x : (sᶜ : Set α) => f x.val) i := by
  classical
  let left : {x : Bucket f i // x.val ∈ s} ≃ Bucket (fun x : s => f x.val) i :=
    ⟨fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,
      fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  let right : {x : Bucket f i // x.val ∉ s} ≃ Bucket (fun x : (sᶜ : Set α) => f x.val) i :=
    ⟨fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,
      fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Equiv.sumCompl (fun x : Bucket f i => x.val ∈ s)).symm.trans (Equiv.sumCongr left right)

theorem bucket_card_add [Fintype α] (f : α → ι ⊕ ι) (i : ι ⊕ ι) :
    Nat.card (Bucket f i) =
      Nat.card (Bucket (fun x : s => f x.val) i) + Nat.card (Bucket (fun x : (sᶜ : Set α) => f x.val) i) := by
  classical
  rw [Nat.card_congr (bucketPartition (s := s) f i),Nat.card_sum]

/-- Count the compatible completions after deducting the prescribed pairs from each bucket. -/
theorem card_taggedCompletions_eq_prod_factorial [Fintype α] [Fintype ι]
    (f : α → ι ⊕ ι) (p : PerfectPairing s) (sizes : ι → ℕ)
    (hp : ∀ x : s, f (p.val x).val = (f x.val).swap)
    (hleft : ∀ i, Nat.card (Bucket f (.inl i)) = sizes i)
    (hright : ∀ i, Nat.card (Bucket f (.inr i)) = sizes i) :
    Nat.card (TaggedCompletions f p) =
      ∏ i, (sizes i - Nat.card (Bucket (fun x : s => f x.val) (.inl i)))! := by
  classical
  rw [Nat.card_congr (taggedCompletionsEquiv f p hp)]
  apply card_tagged_eq_prod_factorial
  · intro i
    have h := bucket_card_add (s := s) f (.inl i)
    rw [hleft i] at h
    omega
  · intro i
    have h := bucket_card_add (s := s) f (.inr i)
    rw [hright i] at h
    have hu := Nat.card_congr (taggedEquivBucketBijections (fun x : s => f x.val) ⟨p,hp⟩ i)
    omega

end OpenProblems.QEDE060.PerfectPairing
