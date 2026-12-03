import Mathlib.Tactic.Abel
import Solutions.QEDE060.CycleUnrooted

/-!
# Intersecting cycles require a third incident slot

When all used vertices have only two available slots, following
partners forces a unique cycle through each occupied vertex.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {n k l : ℕ} [NeZero k] [NeZero l]

/-- Every vertex has at most two of its slots in the given support. -/
def AtMostTwoSlots (S : Set (Fin n × Fin 5)) : Prop :=
  ∀ (v : Fin n) (a b c : Fin 5), a ≠ b → (v,a) ∈ S → (v,b) ∈ S → (v,c) ∈ S → c = a ∨ c = b

/-- All the slots used by a witness lie in a chosen support. -/
def UsesSlots (a : CycleLabel n k) (S : Set (Fin n × Fin 5)) : Prop :=
  ∀ i t, stub a i t ∈ S

omit [NeZero k] [NeZero l] in
private theorem slot_match {S : Set (Fin n × Fin 5)} (hS : AtMostTwoSlots S)
    {a : CycleLabel n k} {b : CycleLabel n l} (ha : UsesSlots a S) (hb : UsesSlots b S)
    (i : Fin k) (j : Fin l) (h : a.1 i = b.1 j) (t : Bool) :
    stub a i t = stub b j false ∨ stub a i t = stub b j true := by
  have hne : b.2 j false ≠ b.2 j true :=
    fun e => Bool.false_ne_true ((b.2 j).injective e)
  have hc : (b.1 j,a.2 i t) ∈ S := by
    rw [← h]
    exact ha i t
  rcases hS (b.1 j) _ _ _ hne (hb j false) (hb j true) hc with h₀ | h₁
  · exact Or.inl (Prod.ext h h₀)
  · exact Or.inr (Prod.ext h h₁)

private theorem all_from_rotate {k : ℕ} [NeZero k] {P : Fin k → Prop} (i : Fin k) (hi : P i)
    (hstep : ∀ j, P j → P (finRotate k j)) (j : Fin k) : P j := by
  have h (t : ℕ) : P ((finRotate k)^[t] i) := by
    induction t with
    | zero => exact hi
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  have hj : (finRotate k)^[(j-i).val] i = j := by
    rw [← finCycle_eq_finRotate_iterate (k := j-i), finCycle_apply]
    abel
  simpa only [hj] using h (j-i).val

omit [NeZero l] in
private theorem range_subset_of_intersection {p : Pairing n} {S : Set (Fin n × Fin 5)}
    (hS : AtMostTwoSlots S) {a : CycleLabel n k} {b : CycleLabel n l}
    (ha : UsesSlots a S) (hb : UsesSlots b S)
    (hA : Realizes (finRotate k) p a) (hB : Realizes (finRotate l) p b)
    (i : Fin k) (j : Fin l) (he : a.1 i = b.1 j) :
    Set.range a.1 ⊆ Set.range b.1 := by
  have hstep (i : Fin k) (hi : a.1 i ∈ Set.range b.1) :
      a.1 (finRotate k i) ∈ Set.range b.1 := by
    obtain ⟨j,hj⟩ := hi
    rcases slot_match hS ha hb i j hj.symm false with h₀ | h₁
    · have h : stub a (finRotate k i) true = stub b (finRotate l j) true :=
        (hA i).symm.trans ((congrArg p.partner h₀).trans (hB j))
      exact ⟨finRotate l j, congrArg Prod.fst h.symm⟩
    · let j' := (finRotate l).symm j
      have hB' : p.partner (stub b j' false) = stub b j true := by
        simpa only [Equiv.apply_symm_apply,j'] using hB j'
      have hRev : p.partner (stub b j true) = stub b j' false := by rw [← hB',p.involutive]
      have h : stub a (finRotate k i) true = stub b j' false :=
        (hA i).symm.trans ((congrArg p.partner h₁).trans hRev)
      exact ⟨j',congrArg Prod.fst h.symm⟩
  rintro _ ⟨u,rfl⟩
  exact all_from_rotate i ⟨j,he.symm⟩ hstep u

private theorem eq_of_same_range {p : Pairing n} {S : Set (Fin n × Fin 5)} (hS : AtMostTwoSlots S)
    (a b : CanonicalRealized p k) (ha : UsesSlots a.val S) (hb : UsesSlots b.val S)
    (hRange : Set.range a.val.1 = Set.range b.val.1) : a = b := by
  have h₀ : a.val.1 0 = b.val.1 0 := by
    have ha₀ : a.val.1 0 ∈ Set.range b.val.1 := hRange ▸ (Exists.intro 0 rfl)
    have hb₀ : b.val.1 0 ∈ Set.range a.val.1 := hRange.symm ▸ (Exists.intro 0 rfl)
    obtain ⟨i,hi⟩ := ha₀
    obtain ⟨j,hj⟩ := hb₀
    apply le_antisymm
    · rw [← hj]; exact a.property.2.1 _
    · rw [← hi]; exact b.property.2.1 _
  have hout₀ : stub a.val 0 false = stub b.val 0 false := by
    rcases slot_match hS ha hb 0 0 h₀ false with h | h
    · exact h
    · have hfalse := congrArg Prod.snd h
      rcases slot_match hS ha hb 0 0 h₀ true with h' | h'
      · have ht := congrArg Prod.snd h'
        change a.val.2 0 false = b.val.2 0 true at hfalse
        change a.val.2 0 true = b.val.2 0 false at ht
        have hbad : b.val.2 0 true < b.val.2 0 false := by
          simpa only [hfalse,ht] using a.property.2.2
        exact False.elim (lt_asymm b.property.2.2 hbad)
      · exact False.elim (Bool.false_ne_true ((a.val.2 0).injective
          (hfalse.trans (congrArg Prod.snd h').symm)))
  have hprop (i : Fin k) (hi : stub a.val i false = stub b.val i false) :
      stub a.val (finRotate k i) false = stub b.val (finRotate k i) false := by
    have hnext : stub a.val (finRotate k i) true = stub b.val (finRotate k i) true :=
      (a.property.1 i).symm.trans ((congrArg p.partner hi).trans (b.property.1 i))
    have hv := congrArg Prod.fst hnext
    rcases slot_match hS ha hb _ _ hv false with h | h
    · exact h
    · exact False.elim (Bool.false_ne_true ((a.val.2 (finRotate k i)).injective
        (congrArg Prod.snd (h.trans hnext.symm))))
  have hout (i : Fin k) : stub a.val i false = stub b.val i false :=
    all_from_rotate 0 hout₀ hprop i
  have hin (i : Fin k) : stub a.val i true = stub b.val i true := by
    let j := (finRotate k).symm i
    have he := (a.property.1 j).symm.trans ((congrArg p.partner (hout j)).trans (b.property.1 j))
    simpa only [Equiv.apply_symm_apply,j] using he
  apply Subtype.ext
  apply Prod.ext
  · apply Function.Embedding.ext
    intro i
    exact congrArg Prod.fst (hout i)
  · funext i
    apply Function.Embedding.ext
    intro t
    cases t
    · exact congrArg Prod.snd (hout i)
    · exact congrArg Prod.snd (hin i)

/-- Two realized cycles supported on at most two slots per vertex coincide whenever they meet. -/
theorem eq_of_intersecting_twoSlots {p : Pairing n} {S : Set (Fin n × Fin 5)} (hS : AtMostTwoSlots S)
    (a : CanonicalRealized p k) (b : CanonicalRealized p l)
    (ha : UsesSlots a.val S) (hb : UsesSlots b.val S) (i : Fin k) (j : Fin l)
    (he : a.val.1 i = b.val.1 j) : k = l ∧ HEq a b := by
  have hRange : Set.range a.val.1 = Set.range b.val.1 := subset_antisymm
    (range_subset_of_intersection hS ha hb a.property.1 b.property.1 i j he)
    (range_subset_of_intersection hS hb ha b.property.1 a.property.1 j i he.symm)
  have hk : k = l := by
    have h := congrArg Set.ncard hRange
    rw [Set.ncard_range_of_injective a.val.1.injective, Set.ncard_range_of_injective b.val.1.injective,
      Nat.card_fin, Nat.card_fin] at h
    exact h
  subst l
  exact ⟨rfl,heq_of_eq (eq_of_same_range hS a b ha hb hRange)⟩

end OpenProblems.QEDE060.CycleWitness
