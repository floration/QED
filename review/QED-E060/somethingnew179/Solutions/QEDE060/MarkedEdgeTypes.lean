import Mathlib.Logic.Embedding.Set
import Solutions.QEDE060.PairingEdgeSampling
import Solutions.QEDE060.RainbowSpectralAssignment

/-!
# Colour types of sampled edges

For a balanced proper three-colouring there are (5m) edges of each of the
three types. Under two colourings, a pair of required types consists of
two distinct joint edge types; their masses are read from the spectra.
-/

open Finset
open QEDE060 QEDE060.DoubleRainbow

namespace OpenProblems.QEDE060.MarkedEdgeSampling

variable {n : ℕ} {γ : Type*}

def UnorderedType (x y a b : γ) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def EdgeHasType {p : Pairing n} (c : Fin n → γ) (a b : γ) (e : Edge p) : Prop :=
  UnorderedType (c (endpoint e false).1) (c (endpoint e true).1) a b

noncomputable def edgeTypeCount (p : Pairing n) (c : Fin n → γ) (a b : γ) : ℕ :=
  Nat.card {e : Edge p // EdgeHasType c a b e}

private abbrev Directed (p : Pairing n) (c : Fin n → γ) (a b : γ) :=
  {x : HalfEdge n // c x.1 = a ∧ c (p.partner x).1 = b}

noncomputable def directedTypeCount (p : Pairing n) (c : Fin n → γ) (a b : γ) : ℕ :=
  Nat.card (Directed p c a b)

theorem edgeTypeCount_swap (p : Pairing n) (c : Fin n → γ) (a b : γ) :
    edgeTypeCount p c a b = edgeTypeCount p c b a := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => or_comm)

private theorem edgeOf_directed_type {p : Pairing n} {c : Fin n → γ} {a b : γ}
    (x : Directed p c a b) : EdgeHasType c a b (edgeOf p x.val) := by
  obtain ⟨i,hi⟩ := endpoint_direction_exists p x.val
  have hn := (partner_endpoint (edgeOf p x.val) i).symm.trans (congrArg p.partner hi)
  cases i
  · exact Or.inl ⟨(congrArg (fun z => c z.1) hi).trans x.property.1,
      (congrArg (fun z => c z.1) hn).trans x.property.2⟩
  · exact Or.inr ⟨(congrArg (fun z => c z.1) hn).trans x.property.2,
      (congrArg (fun z => c z.1) hi).trans x.property.1⟩

/-- An edge of a type between distinct colours has a unique starting
half-edge in the first colour class. -/
noncomputable def directedEdgeEquiv (p : Pairing n) (c : Fin n → γ) {a b : γ} (hab : a ≠ b) :
    Directed p c a b ≃ {e : Edge p // EdgeHasType c a b e} := by
  let f (x : Directed p c a b) : {e : Edge p // EdgeHasType c a b e} :=
    ⟨edgeOf p x.val, edgeOf_directed_type x⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    have hh : edgeOf p x.val = edgeOf p y.val := congrArg Subtype.val he
    obtain ⟨i,hi⟩ := endpoint_direction_exists p x.val
    obtain ⟨j,hj⟩ := endpoint_direction_exists p y.val
    rw [← hh] at hj
    have hij : i = j := by
      by_contra hn
      have hflip : j = !i := by cases i <;> cases j <;> simp_all
      have hxy : p.partner x.val = y.val := by rw [← hi, partner_endpoint, ← hflip, hj]
      exact hab (y.property.1.symm.trans (hxy ▸ x.property.2))
    exact Subtype.ext (hi.symm.trans (hij ▸ hj))
  · intro e
    rcases e.property with h | h
    · let x : Directed p c a b := ⟨endpoint e.val false, h.1, by
        simpa only [partner_endpoint, Bool.not_false] using h.2⟩
      exact ⟨x, Subtype.ext (edgeOf_endpoint e.val false)⟩
    · let x : Directed p c a b := ⟨endpoint e.val true, h.2, by
        simpa only [partner_endpoint, Bool.not_true] using h.1⟩
      exact ⟨x, Subtype.ext (edgeOf_endpoint e.val true)⟩

theorem edgeTypeCount_eq_directed (p : Pairing n) (c : Fin n → γ) {a b : γ} (hab : a ≠ b) :
    edgeTypeCount p c a b = directedTypeCount p c a b :=
  Nat.card_congr (directedEdgeEquiv p c hab).symm

private theorem directedTypeCount_self {p : Pairing n} {c : Fin n → γ}
    (hc : ∀ x : HalfEdge n, c x.1 ≠ c (p.partner x).1) (a : γ) : directedTypeCount p c a a = 0 := by
  classical
  let : IsEmpty (Directed p c a a) := ⟨fun x => hc x.val (x.property.1.trans x.property.2.symm)⟩
  simp [directedTypeCount, Nat.card_eq_fintype_card]

private theorem outgoing_count (p : Pairing n) (c : Fin n → Fin 3) (a : Fin 3) :
    (∑ b, directedTypeCount p c a b) = 5 * Nat.card {v // c v = a} := by
  classical
  let e : (Σ b : Fin 3, Directed p c a b) ≃ {x : HalfEdge n // c x.1 = a} :=
    ⟨fun z => ⟨z.2.val, z.2.property.1⟩,
      fun x => ⟨c (p.partner x.val).1, ⟨x.val,x.property,rfl⟩⟩,
      by rintro ⟨b,x,hx,hb⟩; subst b; rfl,
      fun _ => rfl⟩
  let e' : {x : HalfEdge n // c x.1 = a} ≃ {v // c v = a} × Fin 5 :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun z => ⟨(z.1.val,z.2),z.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr (e.trans e')
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_prod, Nat.card_fin] at h
  simpa only [directedTypeCount, Nat.card_eq_fintype_card, Nat.mul_comm] using h

/-- The three colour classes have equal total incident degrees. Solving
their three equations yields exactly (5m) edges per unordered type. -/
theorem balanced_edgeTypeCount {m : ℕ} {p : Pairing (6 * m)} {c : Fin (6 * m) → Fin 3}
    (hc : c ∈ p.balancedRainbowColourings) {a b : Fin 3} (hab : a ≠ b) :
    edgeTypeCount p c a b = 5 * m := by
  have h (u : Fin 3) := outgoing_count p c u
  have hb (u : Fin 3) : Nat.card {v // c v = u} = 2 * m := by
    change Nat.card (↥{v | c v = u} : Type) = _
    rw [Nat.card_coe_set_eq]
    exact hc.2 u
  simp only [hb, Fin.sum_univ_three] at h
  have h01 := edgeTypeCount_eq_directed p c (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := edgeTypeCount_eq_directed p c (show (0 : Fin 3) ≠ 2 by decide)
  have h10 := edgeTypeCount_eq_directed p c (show (1 : Fin 3) ≠ 0 by decide)
  have h12 := edgeTypeCount_eq_directed p c (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := edgeTypeCount_eq_directed p c (show (2 : Fin 3) ≠ 0 by decide)
  have h21 := edgeTypeCount_eq_directed p c (show (2 : Fin 3) ≠ 1 by decide)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [directedTypeCount_self hc.1.1, ← h01, ← h02, zero_add] at h0
  rw [directedTypeCount_self hc.1.1, ← h10, ← h12, add_zero, edgeTypeCount_swap p c 1 0] at h1
  rw [directedTypeCount_self hc.1.1, ← h20, ← h21, add_zero,
    edgeTypeCount_swap p c 2 0, edgeTypeCount_swap p c 2 1] at h2
  fin_cases a <;> fin_cases b <;> try contradiction
  · exact (show edgeTypeCount p c 0 1 = 5*m by omega)
  · exact (show edgeTypeCount p c 0 2 = 5*m by omega)
  · exact (edgeTypeCount_swap p c 1 0).trans (show edgeTypeCount p c 0 1 = 5*m by omega)
  · exact (show edgeTypeCount p c 1 2 = 5*m by omega)
  · exact (edgeTypeCount_swap p c 2 0).trans (show edgeTypeCount p c 0 2 = 5*m by omega)
  · exact (edgeTypeCount_swap p c 2 1).trans (show edgeTypeCount p c 1 2 = 5*m by omega)

theorem balanced_probability_types {m j : ℕ} (hm : 0 < m) {p : Pairing (6 * m)}
    {c : Fin (6 * m) → Fin 3} (hc : c ∈ p.balancedRainbowColourings)
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    probability (fun f : Sample j (Edge p) => ∀ i, EdgeHasType c (a i) (b i) (f i)) =
      (1 / 3 : ℝ)^j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [probability_coordinates]
  calc
    _ = ∏ _i : Fin j, (1 / 3 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      have h := balanced_edgeTypeCount hc (hab i)
      change Nat.card {e : Edge p // EdgeHasType c (a i) (b i) e} = 5*m at h
      rw [h, card_edge_mulSix]
      push_cast
      field_simp [hm'.ne']
      norm_num
    _ = _ := by simp

private theorem directedTypeCount_eq_assignedMass {p : Pairing n} {c : Fin n → ColourPair}
    {s : Fin n → FactorSpectrum} (hs : hasAssignedSpectra c s p) {a b : ColourPair}
    (hab : tangentAdjacent a b) : directedTypeCount p c a b = assignedMass c s a b := by
  have hc : p ∈ compatible c (observedSlots c p) :=
    (compatible_iff_observed c (observedSlots c p) p).mpr ⟨hs.1,rfl⟩
  have hmass : directedTypeCount p c a b = slotMass c (observedSlots c p) a b := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun x => by
      rw [hc x]
  rw [hmass, slotMass_eq_sum_localSlotCount c (observedSlots c p) hab, assignedMass, if_pos hab]
  apply Finset.sum_congr rfl
  intro v _
  rw [← localSpectrum_coord, hs.2 v]
  rfl

theorem edgeTypeCount_eq_assignedMass {p : Pairing n} {c : Fin n → ColourPair}
    {s : Fin n → FactorSpectrum} (hs : hasAssignedSpectra c s p) {a b : ColourPair}
    (hab : tangentAdjacent a b) : edgeTypeCount p c a b = assignedMass c s a b := by
  rw [edgeTypeCount_eq_directed p c (fun h => hab.1 (congrArg Prod.fst h))]
  exact directedTypeCount_eq_assignedMass hs hab

def DoubleType {p : Pairing n} (c : Fin n → ColourPair) (a b r s : Fin 3) (e : Edge p) : Prop :=
  EdgeHasType (fun v => (c v).1) a b e ∧ EdgeHasType (fun v => (c v).2) r s e

private theorem doubleType_cases {p : Pairing n} (c : Fin n → ColourPair) (a b r s : Fin 3) (e : Edge p) :
    DoubleType c a b r s e ↔ EdgeHasType c (a,r) (b,s) e ∨ EdgeHasType c (a,s) (b,r) e := by
  unfold DoubleType EdgeHasType UnorderedType
  simp only [Prod.ext_iff]
  tauto

private theorem doubleType_disjoint {p : Pairing n} (c : Fin n → ColourPair)
    {a b r s : Fin 3} (hab : a ≠ b) (hrs : r ≠ s) :
    Disjoint (EdgeHasType (p := p) c (a,r) (b,s)) (EdgeHasType c (a,s) (b,r)) := by
  rw [disjoint_iff_inf_le]
  intro e h
  change EdgeHasType c (a,r) (b,s) e ∧ EdgeHasType c (a,s) (b,r) e at h
  change False
  rcases h with ⟨h₁ | h₁, h₂ | h₂⟩
  · exact hrs (congrArg Prod.snd (h₁.1.symm.trans h₂.1))
  · exact hab (congrArg Prod.fst (h₁.1.symm.trans h₂.1))
  · exact hab (congrArg Prod.fst (h₂.1.symm.trans h₁.1))
  · exact hrs (congrArg Prod.snd (h₂.1.symm.trans h₁.1))

/-- The two prescribed projected types select the two possible alignments
of the endpoint colours. Their assigned masses add. -/
theorem doubleType_count {p : Pairing n} {c : Fin n → ColourPair} {t : Fin n → FactorSpectrum}
    (ht : hasAssignedSpectra c t p) {a b r s : Fin 3} (hab : a ≠ b) (hrs : r ≠ s) :
    Nat.card {e : Edge p // DoubleType c a b r s e} =
      assignedMass c t (a,r) (b,s) + assignedMass c t (a,s) (b,r) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (doubleType_cases c a b r s))]
  rw [Nat.card_congr (subtypeOrEquiv _ _ (doubleType_disjoint c hab hrs)), Nat.card_sum]
  change edgeTypeCount p c (a,r) (b,s) + edgeTypeCount p c (a,s) (b,r) = _
  rw [edgeTypeCount_eq_assignedMass ht ⟨hab,hrs⟩, edgeTypeCount_eq_assignedMass ht ⟨hab,hrs.symm⟩]

/-- At the uniform spectrum, each of the two allowed joint types has
mass (5/36) per vertex, so their sampling probability is (1/9).
The estimate is uniform over all pairings with the prescribed spectra. -/
theorem doubleType_probability_error {m : ℕ} (hm : 0 < m)
    {p : Pairing (6 * m)} {c : Fin (6 * m) → ColourPair} {t : Fin (6 * m) → FactorSpectrum}
    (ht : hasAssignedSpectra c t p) {a b r s : Fin 3} (hab : a ≠ b) (hrs : r ≠ s)
    {ε : ℝ} (hnear : ∀ u v, tangentAdjacent u v →
      |(assignedMass c t u v : ℝ) / (6 * m : ℕ) - 5 / 36| ≤ ε) :
    |(Nat.card {e : Edge p // DoubleType c a b r s e} : ℝ) / Fintype.card (Edge p) - 1 / 9| ≤
      (4 / 5 : ℝ) * ε := by
  rw [doubleType_count ht hab hrs, card_edge_mulSix]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let x := (assignedMass c t (a,r) (b,s) : ℝ) / (6 * m : ℕ) - 5 / 36
  let y := (assignedMass c t (a,s) (b,r) : ℝ) / (6 * m : ℕ) - 5 / 36
  have hscale :
      (↑(assignedMass c t (a,r) (b,s) + assignedMass c t (a,s) (b,r)) : ℝ) / (15 * m : ℕ) - 1 / 9 =
        (2 / 5 : ℝ) * (x+y) := by
    dsimp [x,y]
    push_cast
    field_simp [hm'.ne']
    ring
  rw [hscale, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  calc
    _ ≤ (2 / 5 : ℝ) * (|x|+|y|) := mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)
    _ ≤ (2 / 5 : ℝ) * (ε+ε) := mul_le_mul_of_nonneg_left
      (add_le_add (hnear (a,r) (b,s) ⟨hab,hrs⟩) (hnear (a,s) (b,r) ⟨hab,hrs.symm⟩)) (by norm_num)
    _ = _ := by ring

end OpenProblems.QEDE060.MarkedEdgeSampling
