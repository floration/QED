import Solutions.QEDE060.CycleUnrooted

/-!
# Agreement with loop and double-edge witnesses

The ordinary cycle witness agrees at lengths one and two with the
events used to characterize simplicity in the model.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {n : ℕ}

private def pairSlots {α : Type*} (a b : α) (h : a ≠ b) : Bool ↪ α :=
  ⟨fun x => if x then b else a, by
    intro x y he
    cases x <;> cases y <;> simp_all⟩

private def loopToCycle (p : Pairing n) (x : p.loopEvents) : CanonicalRealized p 1 := by
  let a : CycleLabel n 1 :=
    (⟨fun _ => x.val.1, fun _ _ _ => Subsingleton.elim _ _⟩,
      fun _ => pairSlots x.val.2 (p.partner x).2 x.property.2.ne)
  refine ⟨a, ?_, ⟨fun _ => le_rfl,x.property.2⟩⟩
  intro i
  exact Prod.ext x.property.1 rfl

private theorem loop_partner (p : Pairing n) (a : CanonicalRealized p 1) :
    p.partner (stub a.val 0 false) = stub a.val 0 true := by
  have h : finRotate 1 0 = 0 := Subsingleton.elim _ _
  simpa only [h] using a.property.1 0

private def cycleToLoop (p : Pairing n) (a : CanonicalRealized p 1) : p.loopEvents := by
  refine ⟨stub a.val 0 false, ?_⟩
  change (p.partner (stub a.val 0 false)).1 = a.val.1 0 ∧
    a.val.2 0 false < (p.partner (stub a.val 0 false)).2
  rw [loop_partner p a]
  exact ⟨rfl,a.property.2.2⟩

/-- The canonical loop representatives are precisely the lesser slots. -/
def loopEquiv (p : Pairing n) : CanonicalRealized p 1 ≃ p.loopEvents where
  toFun := cycleToLoop p
  invFun := loopToCycle p
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Function.Embedding.ext
      intro b
      cases b
      · rfl
      · exact congrArg Prod.snd (loop_partner p a)
  right_inv _ := Subtype.ext rfl

theorem cycleCount_one (p : Pairing n) : cycleCount p 1 = p.loopEvents.ncard := by
  rw [cycleCount, Nat.card_congr (loopEquiv p), Nat.card_coe_set_eq]

private theorem rotate_two_zero : finRotate 2 0 = 1 := by decide
private theorem rotate_two_one : finRotate 2 1 = 0 := by decide

private theorem double_forward (p : Pairing n) (a : CanonicalRealized p 2) :
    p.partner (stub a.val 0 false) = stub a.val 1 true := by
  simpa only [rotate_two_zero] using a.property.1 0

private theorem double_backward (p : Pairing n) (a : CanonicalRealized p 2) :
    p.partner (stub a.val 0 true) = stub a.val 1 false := by
  have he : p.partner (stub a.val 1 false) = stub a.val 0 true := by
    simpa only [rotate_two_one] using a.property.1 1
  rw [← he, p.involutive]

private def cycleToDouble (p : Pairing n) (a : CanonicalRealized p 2) : p.doubleEvents := by
  refine ⟨(a.val.1 0,a.val.2 0 false,a.val.2 0 true), ?_⟩
  have hlt : a.val.1 0 < a.val.1 1 :=
    lt_of_le_of_ne (a.property.2.1 1) (fun h => Fin.zero_ne_one (a.val.1.injective h))
  change a.val.2 0 false < a.val.2 0 true ∧
    a.val.1 0 < (p.partner (stub a.val 0 false)).1 ∧
    (p.partner (stub a.val 0 false)).1 = (p.partner (stub a.val 0 true)).1
  rw [double_forward p a, double_backward p a]
  exact ⟨a.property.2.2,hlt,rfl⟩

private def twoVertices {α : Type*} (a b : α) (h : a ≠ b) : Fin 2 ↪ α :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

private def doubleToCycle (p : Pairing n) (x : p.doubleEvents) : CanonicalRealized p 2 := by
  let u := x.val.1
  let i := x.val.2.1
  let j := x.val.2.2
  let v := p.mateVertex u i
  let iv := (p.partner (u,i)).2
  let jv := (p.partner (u,j)).2
  have hne : jv ≠ iv := by
    intro he
    have hh : p.partner (u,i) = p.partner (u,j) := Prod.ext x.property.2.2 he.symm
    exact x.property.1.ne (congrArg Prod.snd (p.involutive.injective hh))
  let a : CycleLabel n 2 :=
    (twoVertices u v x.property.2.1.ne, fun t =>
      if t = 0 then pairSlots i j x.property.1.ne else pairSlots jv iv hne)
  refine ⟨a, ?_, ⟨?_,x.property.1⟩⟩
  · intro t
    fin_cases t
    · change p.partner (u,i) = (v,iv)
      rfl
    · change p.partner (v,jv) = (u,j)
      have hh : (v,jv) = p.partner (u,j) := Prod.ext x.property.2.2 rfl
      rw [hh,p.involutive]
  · intro t
    fin_cases t
    · exact le_rfl
    · exact x.property.2.1.le

/-- The canonical double-edge representatives start at the lesser of the two vertices. -/
def doubleEquiv (p : Pairing n) : CanonicalRealized p 2 ≃ p.doubleEvents where
  toFun := cycleToDouble p
  invFun := doubleToCycle p
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      fin_cases i
      · rfl
      · exact congrArg Prod.fst (double_forward p a)
    · funext i
      apply Function.Embedding.ext
      intro b
      fin_cases i <;> cases b
      · rfl
      · rfl
      · exact congrArg Prod.snd (double_backward p a)
      · exact congrArg Prod.snd (double_forward p a)
  right_inv x := Subtype.ext rfl

theorem cycleCount_two (p : Pairing n) : cycleCount p 2 = p.doubleEvents.ncard := by
  rw [cycleCount, Nat.card_congr (doubleEquiv p), Nat.card_coe_set_eq]

end OpenProblems.QEDE060.CycleWitness
