import Solutions.QEDE060.DoubleRainbowPairingCount

/-!
# Pairing counts for prescribed local spectra

For fixed colour pairs and fixed spectra at the labelled vertices, the
weights of the spectra count the possible assignments of five half-edges
to four slots. Each reciprocal pair of slots then gives a factorial.
-/

open OpenProblems.QEDE060 Finset
open scoped Nat

namespace QEDE060.DoubleRainbow

variable {n : ℕ}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem count_local_slots : ∀ s : FactorSpectrum,
    #{f ∈ (univ : Finset (Fin 5 → Fin 4)) | localSpectrum f = s.val} = spectrumWeight s := by
  decide +kernel

/-- The multinomial weight counts all five labelled slots with the given spectrum. -/
theorem card_local_slots (s : FactorSpectrum) :
    Nat.card {f : Fin 5 → Fin 4 // localSpectrum f = s.val} = spectrumWeight s := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact count_local_slots s

abbrev AssignedSlots (s : Fin n → FactorSpectrum) :=
  (v : Fin n) → {f : Fin 5 → Fin 4 // localSpectrum f = (s v).val}

private def slotsOf {s : Fin n → FactorSpectrum} (a : AssignedSlots s) : Slots n :=
  fun v => (a v).val

theorem card_assignedSlots (s : Fin n → FactorSpectrum) :
    Nat.card (AssignedSlots s) = ∏ v, spectrumWeight (s v) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  exact prod_congr rfl fun v _ => (Nat.card_eq_fintype_card.symm).trans (card_local_slots (s v))

def observedSlots (c : Fin n → ColourPair) (p : Pairing n) : Slots n :=
  fun v i => tangentSlot (c v) (c (p.partner (v, i)).1)

theorem compatible_iff_observed (c : Fin n → ColourPair) (a : Slots n) (p : Pairing n) :
    p ∈ compatible c a ↔
      (∀ x, tangentAdjacent (c x.1) (c (p.partner x).1)) ∧ observedSlots c p = a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x
      rw [h x]
      exact tangentNeighbour_adjacent _ _
    · funext v i
      change tangentSlot (c v) (c (p.partner (v, i)).1) = a v i
      rw [h (v, i)]
      exact tangentSlot_neighbour _ _
  · rintro ⟨h, rfl⟩ x
    exact (tangentNeighbour_slot _ _ (h x)).symm

def hasAssignedSpectra (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) (p : Pairing n) : Prop :=
  (∀ x, tangentAdjacent (c x.1) (c (p.partner x).1)) ∧
    ∀ v, localSpectrum (observedSlots c p v) = (s v).val

private abbrev SlotPairings (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) :=
  Σ a : AssignedSlots s, (compatible c (slotsOf a) : Type)

private def forgetSlots {c : Fin n → ColourPair} {s : Fin n → FactorSpectrum} (e : SlotPairings c s) :
    {p : Pairing n // hasAssignedSpectra c s p} := by
  obtain ⟨a, p⟩ := e
  have h := (compatible_iff_observed c (slotsOf a) p.val).mp p.property
  refine ⟨p.val, h.1, ?_⟩
  rw [h.2]
  exact fun v => (a v).property

private noncomputable def slotPairingsEquiv (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) :
    SlotPairings c s ≃ {p : Pairing n // hasAssignedSpectra c s p} :=
  Equiv.ofBijective forgetSlots (by
    constructor
    · rintro ⟨a, p⟩ ⟨b, q⟩ h
      have he : p.val = q.val := congrArg Subtype.val h
      have hp := ((compatible_iff_observed c (slotsOf a) p.val).mp p.property).2
      have hq := ((compatible_iff_observed c (slotsOf b) q.val).mp q.property).2
      rw [he, hq] at hp
      have hab : b = a := funext fun v => Subtype.ext (congrFun hp v)
      subst b
      cases Subtype.ext he
      rfl
    · intro p
      let a : AssignedSlots s := fun v => ⟨observedSlots c p.val v, p.property.2 v⟩
      have ha : p.val ∈ compatible c (slotsOf a) :=
        (compatible_iff_observed c (slotsOf a) p.val).mpr ⟨p.property.1, rfl⟩
      exact ⟨⟨a, ⟨p.val, ha⟩⟩, Subtype.ext rfl⟩)

def assignedMass (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) (p q : ColourPair) : ℕ :=
  if tangentAdjacent p q then ∑ v ∈ colourClass c p, spectrumCount (s v) (tangentSlot p q) else 0

private theorem slotMass_eq_assignedMass {s : Fin n → FactorSpectrum} (c : Fin n → ColourPair)
    (a : AssignedSlots s) (p q : ColourPair) : slotMass c (slotsOf a) p q = assignedMass c s p q := by
  by_cases h : tangentAdjacent p q
  · rw [slotMass_eq_sum_localSlotCount c (slotsOf a) h, assignedMass, if_pos h]
    apply sum_congr rfl
    intro v _
    rw [← localSpectrum_coord, show localSpectrum (slotsOf a v) = (s v).val from (a v).property]
    rfl
  · rw [slotMass_of_not_adjacent c (slotsOf a) h, assignedMass, if_neg h]

/-- The exact multiplicity of the prescribed spectra with reciprocal directed masses. -/
theorem card_hasAssignedSpectra (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum)
    (hbalance : ∀ p q, assignedMass c s p q = assignedMass c s q p) :
    Nat.card {p : Pairing n // hasAssignedSpectra c s p} =
      (∏ v, spectrumWeight (s v)) * ∏ k : EdgeColours,
        (if tangentColourIndex k.1 < tangentColourIndex k.2 then assignedMass c s k.1 k.2 else 0)! := by
  classical
  let total : ℕ := ∏ k : EdgeColours,
    (if tangentColourIndex k.1 < tangentColourIndex k.2 then assignedMass c s k.1 k.2 else 0)!
  have htotal (a : AssignedSlots s) : Fintype.card (compatible c (slotsOf a) : Type) = total := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_compatible c (slotsOf a)]
    · simp only [total, slotMass_eq_assignedMass]
    · simpa only [slotMass_eq_assignedMass] using hbalance
  rw [← Nat.card_congr (slotPairingsEquiv c s), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [htotal, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card,
    card_assignedSlots, total]

theorem assignedMass_symm_of_spectra {c : Fin n → ColourPair} {s : Fin n → FactorSpectrum} {P : Pairing n}
    (hP : hasAssignedSpectra c s P) (p q : ColourPair) : assignedMass c s p q = assignedMass c s q p := by
  let a : AssignedSlots s := fun v => ⟨observedSlots c P v, hP.2 v⟩
  have ha : P ∈ compatible c (slotsOf a) :=
    (compatible_iff_observed c (slotsOf a) P).mpr ⟨hP.1, rfl⟩
  rw [← slotMass_eq_assignedMass c a p q, ← slotMass_eq_assignedMass c a q p]
  exact slotMass_symm_of_compatible ha p q

open Classical in
theorem card_hasAssignedSpectra_eq_if (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) :
    Nat.card {p : Pairing n // hasAssignedSpectra c s p} =
      if ∀ p q, assignedMass c s p q = assignedMass c s q p then
        (∏ v, spectrumWeight (s v)) * ∏ k : EdgeColours,
          (if tangentColourIndex k.1 < tangentColourIndex k.2 then assignedMass c s k.1 k.2 else 0)!
      else 0 := by
  split
  · exact card_hasAssignedSpectra c s ‹_›
  · rename_i h
    have hEmpty : IsEmpty {p : Pairing n // hasAssignedSpectra c s p} :=
      ⟨fun p => h (assignedMass_symm_of_spectra p.property)⟩
    exact @Nat.card_of_isEmpty _ hEmpty

end QEDE060.DoubleRainbow
