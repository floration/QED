import Solutions.QEDE060.OverlapObjective
import Solutions.QEDE060.PairingBuckets

/-!
# Pairing counts for two colourings

Once the colour pair of each vertex and the four local slot assignments are
fixed, the compatible pairings are exactly the matchings between opposite
colour-pair buckets. This gives the matching-factor in equation (4.6).
-/

open OpenProblems.QEDE060
open Finset
open scoped Nat

namespace QEDE060

namespace DoubleRainbow

variable {n : ℕ}

abbrev Slots (n : ℕ) := Fin n → Fin 5 → Fin 4
abbrev HalfEdge (n : ℕ) := Fin n × Fin 5
abbrev EdgeColours := ColourPair × ColourPair

def target (colour : Fin n → ColourPair) (slots : Slots n) (x : HalfEdge n) : ColourPair :=
  tangentNeighbour (colour x.1) (slots x.1 x.2)

def compatible (colour : Fin n → ColourPair) (slots : Slots n) : Set (Pairing n) :=
  {p | ∀ x, colour (p.partner x).1 = target colour slots x}

noncomputable def slotMass (colour : Fin n → ColourPair) (slots : Slots n) (p q : ColourPair) : ℕ :=
  Nat.card {x : HalfEdge n // colour x.1 = p ∧ target colour slots x = q}

theorem slotMass_symm_of_compatible {c : Fin n → ColourPair} {slots : Slots n} {P : Pairing n}
    (h : P ∈ compatible c slots) (p q : ColourPair) : slotMass c slots p q = slotMass c slots q p := by
  have htarget (x : HalfEdge n) : target c slots (P.partner x) = c x.1 := by
    rw [← h (P.partner x), P.involutive x]
  apply Nat.card_congr
  exact {
    toFun x := ⟨P.partner x.val, (h x.val).trans x.property.2, (htarget x.val).trans x.property.1⟩
    invFun x := ⟨P.partner x.val, (h x.val).trans x.property.2, (htarget x.val).trans x.property.1⟩
    left_inv x := Subtype.ext (P.involutive x.val)
    right_inv x := Subtype.ext (P.involutive x.val) }

private def orient (p q : ColourPair) : EdgeColours ⊕ EdgeColours :=
  if tangentColourIndex p < tangentColourIndex q then .inl (p, q) else .inr (q, p)

private def readOrientation : EdgeColours ⊕ EdgeColours → EdgeColours
  | .inl k => k
  | .inr k => k.swap

private theorem readOrientation_orient (p q : ColourPair) : readOrientation (orient p q) = (p, q) := by
  unfold orient
  split <;> rfl

private theorem readOrientation_swap (t : EdgeColours ⊕ EdgeColours) :
    readOrientation (Sum.swap t) = (readOrientation t).swap := by cases t <;> rfl

private theorem index_ne_of_adjacent : ∀ p q, tangentAdjacent p q →
    tangentColourIndex p ≠ tangentColourIndex q := by decide

private theorem orient_reverse {p q : ColourPair} (h : tangentAdjacent p q) :
    orient q p = Sum.swap (orient p q) := by
  have hn := index_ne_of_adjacent p q h
  rcases lt_or_gt_of_ne hn with hl | hr
  · simp [orient, hl, not_lt_of_gt hl]
  · simp [orient, hr, not_lt_of_gt hr]

private def tag (colour : Fin n → ColourPair) (slots : Slots n) (x : HalfEdge n) :
    EdgeColours ⊕ EdgeColours := orient (colour x.1) (target colour slots x)

private theorem tag_iff_compatible (colour : Fin n → ColourPair) (slots : Slots n) (p : Pairing n) :
    (∀ x, tag colour slots (p.partner x) = Sum.swap (tag colour slots x)) ↔ p ∈ compatible colour slots := by
  constructor
  · intro h x
    have h' := congrArg readOrientation (h x)
    rw [readOrientation_swap] at h'
    simp only [tag, readOrientation_orient] at h'
    exact congrArg Prod.fst h'
  · intro h x
    have h₁ := h x
    have h₂ := h (p.partner x)
    rw [p.involutive x] at h₂
    change orient (colour (p.partner x).1) (target colour slots (p.partner x)) =
      Sum.swap (orient (colour x.1) (target colour slots x))
    rw [← h₂, h₁]
    exact orient_reverse (tangentNeighbour_adjacent _ _)

private theorem orient_left_iff {p q r s : ColourPair} :
    orient p q = .inl (r, s) ↔ tangentColourIndex r < tangentColourIndex s ∧ p = r ∧ q = s := by
  constructor
  · intro h
    unfold orient at h
    split at h
    · rename_i hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact ⟨hlt, rfl, rfl⟩
    · cases h
  · rintro ⟨h, rfl, rfl⟩
    simp [orient, h]

private theorem orient_right_iff {p q r s : ColourPair} (ha : tangentAdjacent p q) :
    orient p q = .inr (r, s) ↔ tangentColourIndex r < tangentColourIndex s ∧ p = s ∧ q = r := by
  constructor
  · intro h
    have h' := congrArg Sum.swap h
    rw [← orient_reverse ha] at h'
    obtain ⟨hl, hq, hp⟩ := orient_left_iff.mp h'
    exact ⟨hl, hp, hq⟩
  · intro h
    have h' : orient q p = .inl (r, s) := orient_left_iff.mpr ⟨h.1, h.2.2, h.2.1⟩
    rw [orient_reverse ha] at h'
    simpa only [Sum.swap_inl, Sum.swap_swap] using congrArg Sum.swap h'

private noncomputable def orderedMass (colour : Fin n → ColourPair) (slots : Slots n) (k : EdgeColours) : ℕ :=
  if tangentColourIndex k.1 < tangentColourIndex k.2 then slotMass colour slots k.1 k.2 else 0

private theorem card_tag_left (colour : Fin n → ColourPair) (slots : Slots n) (k : EdgeColours) :
    Nat.card (PerfectPairing.Bucket (tag colour slots) (.inl k)) = orderedMass colour slots k := by
  obtain ⟨p, q⟩ := k
  by_cases h : tangentColourIndex p < tangentColourIndex q
  · rw [orderedMass, if_pos h, slotMass]
    apply Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    simp only [tag, orient_left_iff, h, true_and]
  · rw [orderedMass, if_neg h]
    let hEmpty : IsEmpty (PerfectPairing.Bucket (tag colour slots) (.inl (p, q))) :=
      ⟨fun x => h (orient_left_iff.mp x.property).1⟩
    exact @Nat.card_of_isEmpty _ hEmpty

private theorem card_tag_right (colour : Fin n → ColourPair) (slots : Slots n)
    (hbalance : ∀ p q, slotMass colour slots p q = slotMass colour slots q p) (k : EdgeColours) :
    Nat.card (PerfectPairing.Bucket (tag colour slots) (.inr k)) = orderedMass colour slots k := by
  obtain ⟨p, q⟩ := k
  by_cases h : tangentColourIndex p < tangentColourIndex q
  · rw [orderedMass, if_pos h, hbalance p q, slotMass]
    apply Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    have ha : tangentAdjacent (colour x.1) (target colour slots x) := tangentNeighbour_adjacent _ _
    simp only [tag, orient_right_iff ha, h, true_and]
  · rw [orderedMass, if_neg h]
    let hEmpty : IsEmpty (PerfectPairing.Bucket (tag colour slots) (.inr (p, q))) := ⟨fun x => by
      have ha : tangentAdjacent (colour x.val.1) (target colour slots x.val) :=
        tangentNeighbour_adjacent _ _
      exact h ((orient_right_iff ha).mp x.property).1⟩
    exact @Nat.card_of_isEmpty _ hEmpty

/-- Reciprocal slot counts determine the exact factorial completion count. -/
theorem ncard_compatible (colour : Fin n → ColourPair) (slots : Slots n)
    (hbalance : ∀ p q, slotMass colour slots p q = slotMass colour slots q p) :
    (compatible colour slots).ncard =
      ∏ k : EdgeColours, (if tangentColourIndex k.1 < tangentColourIndex k.2
        then slotMass colour slots k.1 k.2 else 0)! := by
  have hset : compatible colour slots =
      {p : Pairing n | ∀ x, tag colour slots (p.partner x) = Sum.swap (tag colour slots x)} :=
    Set.ext fun p => (tag_iff_compatible colour slots p).symm
  rw [hset]
  exact Pairing.ncard_tagged (tag colour slots) (orderedMass colour slots)
    (card_tag_left colour slots) (card_tag_right colour slots hbalance)

def localSlotCount (slots : Fin 5 → Fin 4) (i : Fin 4) : ℕ := #{k ∈ univ | slots k = i}

def localSpectrum (slots : Fin 5 → Fin 4) : SpectrumData.Spectrum :=
  (localSlotCount slots 0, localSlotCount slots 1, localSlotCount slots 2, localSlotCount slots 3)

theorem localSpectrum_coord (slots : Fin 5 → Fin 4) (i : Fin 4) :
    SpectrumData.coord i (localSpectrum slots) = localSlotCount slots i := by
  fin_cases i <;> rfl

def colourClass (colour : Fin n → ColourPair) (p : ColourPair) : Finset (Fin n) :=
  univ.filter fun v => colour v = p

def spectrumOf (slots : Slots n) (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet)
    (v : Fin n) : FactorSpectrum := ⟨localSpectrum (slots v), h v⟩

def spectrumHistogram (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet) (p : ColourPair) (s : FactorSpectrum) : ℕ :=
  #{v ∈ colourClass colour p | spectrumOf slots h v = s}

theorem spectrumHistogram_sum (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet) (p : ColourPair) :
    ∑ s, spectrumHistogram colour slots h p s = #(colourClass colour p) := by
  symm
  exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

private def edgeFibreEquiv (colour : Fin n → ColourPair) (slots : Slots n) {p q : ColourPair}
    (h : tangentAdjacent p q) :
    {x : HalfEdge n // colour x.1 = p ∧ target colour slots x = q} ≃
      (Σ v : {v : Fin n // colour v = p}, {i : Fin 5 // slots v i = tangentSlot p q}) where
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, by
    have he := x.property.2
    unfold target at he
    rw [x.property.1] at he
    simpa only [tangentSlot_neighbour] using congrArg (tangentSlot p) he⟩⟩
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, by
    unfold target
    rw [x.1.property, x.2.property, tangentNeighbour_slot _ _ h]⟩
  left_inv x := Subtype.ext rfl
  right_inv x := by rcases x with ⟨⟨v, _⟩, ⟨i, _⟩⟩; rfl

theorem slotMass_of_not_adjacent (colour : Fin n → ColourPair) (slots : Slots n)
    {p q : ColourPair} (h : ¬ tangentAdjacent p q) : slotMass colour slots p q = 0 := by
  have hEmpty : IsEmpty {x : HalfEdge n // colour x.1 = p ∧ target colour slots x = q} :=
    ⟨fun x => by
      have ha : tangentAdjacent (colour x.val.1) (target colour slots x.val) :=
        tangentNeighbour_adjacent _ _
      rw [x.property.1, x.property.2] at ha
      exact h ha⟩
  exact @Nat.card_of_isEmpty _ hEmpty

theorem slotMass_eq_sum_localSlotCount (colour : Fin n → ColourPair) (slots : Slots n)
    {p q : ColourPair} (ha : tangentAdjacent p q) :
    slotMass colour slots p q = ∑ v ∈ colourClass colour p, localSlotCount (slots v) (tangentSlot p q) := by
  classical
  let j := tangentSlot p q
  calc
    _ = Nat.card (Σ v : {v : Fin n // colour v = p}, {i : Fin 5 // slots v i = j}) :=
      Nat.card_congr (edgeFibreEquiv colour slots ha)
    _ = ∑ v : {v : Fin n // colour v = p}, localSlotCount (slots v) j := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      apply sum_congr rfl
      intro v _
      exact Fintype.card_subtype fun i : Fin 5 => slots v i = j
    _ = ∑ v ∈ colourClass colour p, localSlotCount (slots v) j :=
      (sum_subtype (p := fun v => colour v = p) (colourClass colour p)
        (fun v => by simp [colourClass]) (fun v => localSlotCount (slots v) j)).symm

/-- Each directed bucket size is the corresponding spectrum coordinate summed over vertices. -/
theorem slotMass_eq_spectrumHistogram (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet) {p q : ColourPair} (ha : tangentAdjacent p q) :
    slotMass colour slots p q =
      ∑ s, spectrumHistogram colour slots h p s * spectrumCount s (tangentSlot p q) := by
  classical
  let j := tangentSlot p q
  calc
    _ = ∑ v ∈ colourClass colour p, localSlotCount (slots v) j :=
      slotMass_eq_sum_localSlotCount colour slots ha
    _ = ∑ s, ∑ v ∈ (colourClass colour p).filter (fun v => spectrumOf slots h v = s),
        localSlotCount (slots v) j :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      apply sum_const_nat
      intro v hv
      have he := (mem_filter.mp hv).2
      rw [← he]
      exact (localSpectrum_coord (slots v) j).symm

noncomputable def empiricalOverlap (colour : Fin n → ColourPair) : Overlap :=
  fun p => (#(colourClass colour p) : ℝ) / n

noncomputable def empiricalSpectrum (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet) : SpectralArray :=
  fun p s => (spectrumHistogram colour slots h p s : ℝ) / n

theorem empiricalSpectrum_edgeMass (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet) (p q : ColourPair) :
    spectralEdgeMass (empiricalSpectrum colour slots h) p q = (slotMass colour slots p q : ℝ) / n := by
  by_cases ha : tangentAdjacent p q
  · rw [spectralEdgeMass, if_pos ha, slotMass_eq_spectrumHistogram colour slots h ha]
    simp only [factorEdgeMass, empiricalSpectrum, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv,
      mul_right_comm _ ((n : ℝ)⁻¹), sum_mul]
  · simp [spectralEdgeMass, ha, slotMass_of_not_adjacent colour slots ha]

/-- The finite normalized histogram lies in the same domain as the real objective. -/
theorem empiricalSpectrum_feasible (colour : Fin n → ColourPair) (slots : Slots n)
    (h : ∀ v, localSpectrum (slots v) ∈ spectrumSet)
    (hbalance : ∀ p q, slotMass colour slots p q = slotMass colour slots q p) :
    IsSpectralArray (empiricalSpectrum colour slots h) (empiricalOverlap colour) := by
  refine ⟨fun p s => div_nonneg (by positivity) (by positivity), ?_, fun p q => ?_⟩
  · intro p
    simp only [empiricalSpectrum, empiricalOverlap, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum,
      spectrumHistogram_sum]
  · simp only [empiricalSpectrum_edgeMass, hbalance p q]

end DoubleRainbow

end QEDE060
