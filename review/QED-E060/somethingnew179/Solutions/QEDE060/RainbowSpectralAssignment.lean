import Solutions.QEDE060.BalancedConditioning
import Solutions.QEDE060.SpectrumAssignmentCount

/-!
# The spectra of two locally rainbow colourings
-/

open OpenProblems.QEDE060

namespace QEDE060.DoubleRainbow

variable {n : ℕ}

private def coversRows (f : Fin 5 → Fin 4) : Prop :=
  ∀ r : Fin 2, ∃ i : Fin 5, (f i).val / 2 = r.val

private def coversColumns (f : Fin 5 → Fin 4) : Prop :=
  ∀ r : Fin 2, ∃ i : Fin 5, (f i).val % 2 = r.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem spectrum_mem_iff_covers : ∀ f : Fin 5 → Fin 4,
    localSpectrum f ∈ spectrumSet ↔ coversRows f ∧ coversColumns f := by
  unfold coversRows coversColumns
  decide +kernel

private theorem same_row : ∀ (p : ColourPair) (i j : Fin 4),
    (tangentNeighbour p i).1 = (tangentNeighbour p j).1 ↔ i.val / 2 = j.val / 2 := by decide

private theorem same_column : ∀ (p : ColourPair) (i j : Fin 4),
    (tangentNeighbour p i).2 = (tangentNeighbour p j).2 ↔ i.val % 2 = j.val % 2 := by decide

private theorem first_alternative : ∀ (p : ColourPair) (j : Fin 3), j ≠ p.1 →
    ∃ i : Fin 4, (tangentNeighbour p i).1 = j := by decide

private theorem second_alternative : ∀ (p : ColourPair) (j : Fin 3), j ≠ p.2 →
    ∃ i : Fin 4, (tangentNeighbour p i).2 = j := by decide

private theorem coversRows_iff (p : ColourPair) (f : Fin 5 → Fin 4) :
    coversRows f ↔ ∀ j : Fin 3, j ≠ p.1 → ∃ i : Fin 5, (tangentNeighbour p (f i)).1 = j := by
  constructor
  · intro h j hj
    obtain ⟨k, hk⟩ := first_alternative p j hj
    obtain ⟨i, hi⟩ := h ⟨k.val / 2, by omega⟩
    exact ⟨i, ((same_row p (f i) k).mpr hi).trans hk⟩
  · intro h r
    let k : Fin 4 := ⟨2 * r.val, by omega⟩
    obtain ⟨i, hi⟩ := h (tangentNeighbour p k).1 (tangentNeighbour_adjacent p k).1.symm
    refine ⟨i, ((same_row p (f i) k).mp hi).trans ?_⟩
    change 2 * r.val / 2 = r.val
    omega

private theorem coversColumns_iff (p : ColourPair) (f : Fin 5 → Fin 4) :
    coversColumns f ↔ ∀ j : Fin 3, j ≠ p.2 → ∃ i : Fin 5, (tangentNeighbour p (f i)).2 = j := by
  constructor
  · intro h j hj
    obtain ⟨k, hk⟩ := second_alternative p j hj
    obtain ⟨i, hi⟩ := h ⟨k.val % 2, by omega⟩
    exact ⟨i, ((same_column p (f i) k).mpr hi).trans hk⟩
  · intro h r
    let k : Fin 4 := ⟨r.val, by omega⟩
    obtain ⟨i, hi⟩ := h (tangentNeighbour p k).2 (tangentNeighbour_adjacent p k).2.symm
    refine ⟨i, ((same_column p (f i) k).mp hi).trans ?_⟩
    change r.val % 2 = r.val
    omega

private theorem vertex_spectrum_mem_iff (c : Fin n → ColourPair) (p : Pairing n)
    (h : ∀ x, tangentAdjacent (c x.1) (c (p.partner x).1)) (v : Fin n) :
    localSpectrum (observedSlots c p v) ∈ spectrumSet ↔
      (∀ j, j ≠ (c v).1 → ∃ i : Fin 5, (c (p.partner (v, i)).1).1 = j) ∧
      (∀ j, j ≠ (c v).2 → ∃ i : Fin 5, (c (p.partner (v, i)).1).2 = j) := by
  rw [spectrum_mem_iff_covers, coversRows_iff (c v), coversColumns_iff (c v)]
  have htarget (i : Fin 5) : tangentNeighbour (c v) (observedSlots c p v i) = c (p.partner (v, i)).1 :=
    tangentNeighbour_slot _ _ (h (v, i))
  simp_rw [htarget]

theorem locallyRainbow_pair_iff (c : Fin n → ColourPair) (p : Pairing n) :
    p.LocallyRainbow (fun v => (c v).1) ∧ p.LocallyRainbow (fun v => (c v).2) ↔
      ∃ s : Fin n → FactorSpectrum, hasAssignedSpectra c s p := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hproper (x : HalfEdge n) : tangentAdjacent (c x.1) (c (p.partner x).1) := ⟨h₁.1 x, h₂.1 x⟩
    let s (v : Fin n) : FactorSpectrum :=
      ⟨localSpectrum (observedSlots c p v), (vertex_spectrum_mem_iff c p hproper v).mpr ⟨h₁.2 v, h₂.2 v⟩⟩
    exact ⟨s, hproper, fun _ => rfl⟩
  · rintro ⟨s, h⟩
    have hv (v : Fin n) := (vertex_spectrum_mem_iff c p h.1 v).mp (h.2 v ▸ (s v).property)
    exact ⟨⟨fun x => (h.1 x).1, fun v => (hv v).1⟩, ⟨fun x => (h.1 x).2, fun v => (hv v).2⟩⟩

/-- Each pairing with two locally rainbow colourings has exactly one observed spectrum array. -/
noncomputable def locallyRainbowPairEquiv (c : Fin n → ColourPair) :
    (Σ s : Fin n → FactorSpectrum, {p : Pairing n // hasAssignedSpectra c s p}) ≃
      {p : Pairing n // p.LocallyRainbow (fun v => (c v).1) ∧ p.LocallyRainbow (fun v => (c v).2)} :=
  Equiv.ofBijective (fun z => ⟨z.2.val, (locallyRainbow_pair_iff c z.2.val).mpr ⟨z.1, z.2.property⟩⟩) (by
    constructor
    · rintro ⟨s, p⟩ ⟨t, q⟩ h
      have he : p.val = q.val := congrArg Subtype.val h
      have hs : s = t := by
        funext v
        apply Subtype.ext
        exact (p.property.2 v).symm.trans (he ▸ q.property.2 v)
      subst t
      cases Subtype.ext he
      rfl
    · intro p
      obtain ⟨s, hs⟩ := (locallyRainbow_pair_iff c p.val).mp p.property
      exact ⟨⟨s, ⟨p.val, hs⟩⟩, Subtype.ext rfl⟩)

end QEDE060.DoubleRainbow
