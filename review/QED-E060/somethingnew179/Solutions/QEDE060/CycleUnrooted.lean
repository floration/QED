import Mathlib.Tactic.Abel
import Solutions.QEDE060.CycleWitness

/-!
# Unrooted cycles and the root-orientation factor

A cycle is represented by putting its least vertex first and using the
orientation whose first outgoing slot is smaller than its incoming slot.
Changing the root and orientation gives exactly twice the cycle length
in rooted witnesses. The definition handles loops and double edges too.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {n k : ℕ}

abbrev CycleLabel (n k : ℕ) := Label (Fin k) n

section PositiveLength

variable [NeZero k]

private def move (a : Fin k) (flip : Bool) : Equiv.Perm (Fin k) where
  toFun i := if flip then a - i else a + i
  invFun i := if flip then a - i else i - a
  left_inv := by intro i; cases flip <;> simp
  right_inv := by intro i; cases flip <;> simp

private def flipSlots (flip : Bool) : Equiv.Perm Bool where
  toFun b := if flip then !b else b
  invFun b := if flip then !b else b
  left_inv := by intro b; cases flip <;> cases b <;> rfl
  right_inv := by intro b; cases flip <;> cases b <;> rfl

private theorem move_zero (a : Fin k) (flip : Bool) : move a flip 0 = a := by
  cases flip <;> simp [move]

private def reorient (l : CycleLabel n k) (a : Fin k) (flip : Bool) : CycleLabel n k :=
  ((move a flip).toEmbedding.trans l.1,
    fun i => (flipSlots flip).toEmbedding.trans (l.2 (move a flip i)))

private theorem reorient_realizes (p : Pairing n) {l : CycleLabel n k}
    (h : Realizes (finRotate k) p l) (a : Fin k) (flip : Bool) :
    Realizes (finRotate k) p (reorient l a flip) := by
  intro i
  cases flip
  · have hm : move a false (finRotate k i) = finRotate k (move a false i) := by
      simp only [finRotate_apply, move, Equiv.coe_fn_mk, Bool.false_eq_true, if_false]
      abel
    change p.partner (stub l (move a false i) false) = stub l (move a false (finRotate k i)) true
    rw [hm]
    exact h _
  · have hm : finRotate k (move a true (finRotate k i)) = move a true i := by
      simp only [finRotate_apply, move, Equiv.coe_fn_mk, if_true]
      abel
    have hh := h (move a true (finRotate k i))
    rw [hm] at hh
    change p.partner (stub l (move a true i) true) = stub l (move a true (finRotate k i)) false
    rw [← hh, p.involutive]

private def undo (a : Fin k) (flip : Bool) : Fin k := if flip then a else -a

private theorem move_undo (a : Fin k) (flip : Bool) (i : Fin k) :
    move a flip (move (undo a flip) flip i) = i := by
  cases flip <;> simp [move,undo]

private theorem reorient_undo (l : CycleLabel n k) (a : Fin k) (flip : Bool) :
    reorient (reorient l a flip) (undo a flip) flip = l := by
  apply Prod.ext
  · apply Function.Embedding.ext
    intro i
    change l.1 (move a flip (move (undo a flip) flip i)) = l.1 i
    rw [move_undo]
  · funext i
    apply Function.Embedding.ext
    intro b
    change l.2 (move a flip (move (undo a flip) flip i)) (flipSlots flip (flipSlots flip b)) = l.2 i b
    rw [move_undo]
    cases flip <;> cases b <;> rfl

/-- Least root vertex and the increasing order of the two slots at the root. -/
def Canonical (l : CycleLabel n k) : Prop :=
  (∀ i, l.1 0 ≤ l.1 i) ∧ l.2 0 false < l.2 0 true

private theorem reorient_root_sign {l : CycleLabel n k} (h : Canonical l)
    (a i : Fin k) (flip : Bool) (hi : move a flip i = 0) :
    (reorient l a flip).2 i false < (reorient l a flip).2 i true ↔ flip = false := by
  change l.2 (move a flip i) (flipSlots flip false) < l.2 (move a flip i) (flipSlots flip true)
    ↔ flip = false
  rw [hi]
  cases flip
  · exact ⟨fun _ => rfl, fun _ => h.2⟩
  · simp [flipSlots, not_lt_of_ge h.2.le]

private theorem reorient_inj {l r : CycleLabel n k} (hl : Canonical l) (hr : Canonical r)
    {a c : Fin k} {flip mode : Bool} (h : reorient l a flip = reorient r c mode) :
    l = r ∧ a = c ∧ flip = mode := by
  let i := (move a flip).symm 0
  let j := (move c mode).symm 0
  have hi : move a flip i = 0 := (move a flip).apply_symm_apply _
  have hj : move c mode j = 0 := (move c mode).apply_symm_apply _
  have hv (x : Fin k) : l.1 (move a flip x) = r.1 (move c mode x) :=
    congrArg (fun w : CycleLabel n k => w.1 x) h
  have hroot : l.1 0 = r.1 0 := le_antisymm
    (calc l.1 0 ≤ l.1 (move a flip j) := hl.1 _
          _ = r.1 (move c mode j) := hv j
          _ = r.1 0 := congrArg (fun x => r.1 x) hj)
    (calc r.1 0 ≤ r.1 (move c mode i) := hr.1 _
          _ = l.1 (move a flip i) := (hv i).symm
          _ = l.1 0 := congrArg (fun x => l.1 x) hi)
  have hi' : move c mode i = 0 := by
    apply r.1.injective
    rw [← hv, hi, hroot]
  have hsign : (flip = false) ↔ mode = false := by
    rw [← reorient_root_sign hl a i flip hi, ← reorient_root_sign hr c i mode hi', h]
  have hf : flip = mode := by cases flip <;> cases mode <;> simp_all
  subst mode
  have hind : move a flip i = move c flip i := hi.trans hi'.symm
  have ha : a = c := by
    cases flip
    · change a + i = c + i at hind
      exact add_right_cancel hind
    · change a - i = c - i at hind
      exact sub_left_inj.mp hind
  subst c
  have hEq := congrArg (fun w => reorient w (undo a flip) flip) h
  rw [reorient_undo, reorient_undo] at hEq
  exact ⟨hEq,rfl,rfl⟩

private theorem exists_canonical_reorient (l : CycleLabel n k) :
    ∃ (a : Fin k) (flip : Bool), Canonical (reorient l a flip) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) l.1
    Finset.univ_nonempty
  have hroot (flip : Bool) : ∀ i, (reorient l a flip).1 0 ≤ (reorient l a flip).1 i := by
    intro i
    change l.1 (move a flip 0) ≤ l.1 (move a flip i)
    rw [move_zero]
    exact ha _ (Finset.mem_univ _)
  have hne : l.2 a false ≠ l.2 a true :=
    fun h => Bool.false_ne_true ((l.2 a).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨a,false,hroot false,?_⟩
    change l.2 (move a false 0) false < l.2 (move a false 0) true
    rwa [move_zero]
  · refine ⟨a,true,hroot true,?_⟩
    change l.2 (move a true 0) true < l.2 (move a true 0) false
    rwa [move_zero]

/-- Distinct unoriented cycles, with copies of parallel edges distinguished by their slots. -/
abbrev CanonicalRealized (p : Pairing n) (k : ℕ) [NeZero k] :=
  {l : CycleLabel n k // Realizes (finRotate k) p l ∧ Canonical l}

/-- Choose the root index and traversal direction of a cycle. -/
noncomputable def orientEquiv (p : Pairing n) :
    (CanonicalRealized p k × Fin k × Bool) ≃ {l : CycleLabel n k // Realizes (finRotate k) p l} :=
  Equiv.ofBijective
    (fun z => ⟨reorient z.1.val z.2.1 z.2.2, reorient_realizes p z.1.property.1 _ _⟩)
    (by
      constructor
      · rintro ⟨l,a,b⟩ ⟨r,c,d⟩ h
        obtain ⟨hl,ha,hb⟩ := reorient_inj l.property.2 r.property.2 (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext hl) (Prod.ext ha hb)
      · intro w
        obtain ⟨a,b,hb⟩ := exists_canonical_reorient w.val
        let l : CanonicalRealized p k := ⟨reorient w.val a b, reorient_realizes p w.property _ _, hb⟩
        exact ⟨(l,undo a b,b), Subtype.ext (reorient_undo w.val a b)⟩)

/-- Rooting and orientation preserve the set of occupied vertices. -/
theorem orientEquiv_range (p : Pairing n) (z : CanonicalRealized p k × Fin k × Bool) :
    Set.range (orientEquiv p z).val.1 = Set.range z.1.val.1 := by
  change Set.range (fun i => z.1.val.1 (move z.2.1 z.2.2 i)) = Set.range z.1.val.1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(move z.2.1 z.2.2).symm i, congrArg (fun x => z.1.val.1 x)
      ((move z.2.1 z.2.2).apply_symm_apply i)⟩

noncomputable def cycleCount (p : Pairing n) (k : ℕ) [NeZero k] : ℕ :=
  Nat.card (CanonicalRealized p k)

/-- There are k choices of root and two orientations of each realized cycle. -/
theorem orientedCount_eq (p : Pairing n) :
    orientedCount k p = (2*k) * cycleCount p k := by
  have h := Nat.card_congr (orientEquiv (k := k) p)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h
  change cycleCount p k * (k * 2) = orientedCount k p at h
  rw [← h]
  ring

noncomputable def meanCycleCount (k : ℕ) [NeZero k] (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (cycleCount p k : ℝ)) / Fintype.card (Pairing n)

theorem meanCycleCount_eq_rooted (n : ℕ) :
    meanCycleCount k n = meanRootedCount (finRotate k) n / (2 * k : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  apply (eq_div_iff (by positivity : (2 * k : ℝ) ≠ 0)).2
  unfold meanCycleCount meanRootedCount
  simp_rw [orientedCount_eq, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring

/-- Exact ordinary mean for a single fixed-length cycle. -/
theorem meanCycleCount_even (m : ℕ) (h : k ≤ 5*m) :
    meanCycleCount k (2*m) =
      ((2*m : ℕ).descFactorial k : ℝ) * 20^k /
        (∏ i ∈ Finset.range k, (2 * ((5*m-k : ℕ) + i) + 1 : ℝ)) / (2*k : ℝ) := by
  rw [meanCycleCount_eq_rooted, meanRootedCount_even m (finRotate k) (by simpa using h)]
  simp

open Filter Topology

/-- The expected number of length-k cycles tends to 4^k/(2k). -/
theorem tendsto_meanCycleCount_even :
    Tendsto (fun m : ℕ => meanCycleCount k (2*m)) atTop (𝓝 (4^k / (2*k) : ℝ)) := by
  simp_rw [meanCycleCount_eq_rooted]
  simpa only [Fintype.card_fin] using (tendsto_meanRootedCount_even (finRotate k)).div_const (2*k : ℝ)

end PositiveLength

end OpenProblems.QEDE060.CycleWitness
