import Solutions.QEDE060.PairingPrescribed

/-!
# Exact replacement of marked pairs by pairs using new half-edges

Both completions are indexed by the same pairing on the unused old
half-edges. The new half-edge labels specify all links of the surgery.
-/

namespace OpenProblems.QEDE060

namespace PerfectPairing

variable {α β γ L : Type*}

private def relabel (e : α ≃ β) (p : PerfectPairing α) : PerfectPairing β :=
  ofInvolutive (fun x => e (p.val (e.symm x)))
    (fun x => by
      change e (p.val (e.symm (e (p.val (e.symm x))))) = x
      rw [e.symm_apply_apply, p.involutive, e.apply_symm_apply])
    (fun x h => p.property.2 _ (e.injective (h.trans (e.apply_symm_apply x).symm)))

@[simp]
private theorem relabel_apply (e : α ≃ β) (p : PerfectPairing α) (x : β) :
    (relabel e p).val x = e (p.val (e.symm x)) := rfl

/-- Transport a perfect pairing through a relabelling of its stubs. -/
def relabelEquiv (e : α ≃ β) : PerfectPairing α ≃ PerfectPairing β where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv p := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv p := Subtype.ext (Equiv.ext fun x => by simp)

@[simp]
theorem relabelEquiv_apply (e : α ≃ β) (p : PerfectPairing α) (x : β) :
    (relabelEquiv e p).val x = e (p.val (e.symm x)) := rfl

/-- The copies of the fixed old stubs, together with all new stubs. -/
def enlargedSupport (s : Set α) (β : Type*) : Set (α ⊕ β)
  | .inl x => x ∈ s
  | .inr _ => True

private def enlargedSupportEquiv (s : Set α) (β : Type*) :
    s ⊕ β ≃ enlargedSupport s β where
  toFun
    | .inl a => ⟨Sum.inl a, a.property⟩
    | .inr b => ⟨Sum.inr b, trivial⟩
  invFun
    | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩
    | ⟨.inr b, _⟩ => .inr b
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> rfl

private def unusedEquiv (s : Set α) (β : Type*) :
    (sᶜ : Set α) ≃ ((enlargedSupport s β)ᶜ : Set (α ⊕ β)) where
  toFun a := ⟨Sum.inl a, a.property⟩
  invFun
    | ⟨.inl a, ha⟩ => ⟨a, ha⟩
    | ⟨.inr _, h⟩ => False.elim (h trivial)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · exact False.elim (h trivial)

/-- Replace the pairing on a fixed set of old stubs by any pairing on that
set together with the new stubs. -/
noncomputable def enlargeCompletionsEquiv {s : Set α}
    (old : PerfectPairing s) (new : PerfectPairing (enlargedSupport s β)) :
    {q : PerfectPairing α // ∀ x : s, q.val x = (old.val x).val} ≃
      {q : PerfectPairing (α ⊕ β) //
        ∀ x : enlargedSupport s β, q.val x = (new.val x).val} :=
  ((completionsEquiv old).trans (relabelEquiv (unusedEquiv s β))).trans
    (completionsEquiv new).symm

theorem enlargeCompletionsEquiv_apply_unused {s : Set α}
    (old : PerfectPairing s) (new : PerfectPairing (enlargedSupport s β))
    (p : {q : PerfectPairing α // ∀ x : s, q.val x = (old.val x).val}) (x : (sᶜ : Set α)) :
    (enlargeCompletionsEquiv old new p).val.val (Sum.inl x.val) = Sum.inl (p.val.val x) := by
  let e := unusedEquiv s β
  let q := relabel e (completionsEquiv old p)
  calc
    _ = (q.val (e x)).val := glue_apply_compl new q (e x)
    _ = _ := by
      change (e ((completionsEquiv old p).val (e.symm (e x)))).val = _
      rw [e.symm_apply_apply]
      rfl

private def splicePartner (extra : PerfectPairing γ) : L ⊕ (L ⊕ γ) → L ⊕ (L ⊕ γ)
  | .inl x => .inr (.inl x)
  | .inr (.inl x) => .inl x
  | .inr (.inr y) => .inr (.inr (extra.val y))

private def splicePairing (L : Type*) (extra : PerfectPairing γ) : PerfectPairing (L ⊕ (L ⊕ γ)) :=
  ofInvolutive (splicePartner extra)
    (by
      rintro (a | a | b)
      · rfl
      · rfl
      · simp only [splicePartner, extra.involutive b])
    (by
      rintro (a | a | b)
      · exact Sum.inr_ne_inl
      · exact Sum.inl_ne_inr
      · intro h
        exact extra.property.2 b (Sum.inr_injective (Sum.inr_injective h)))

private noncomputable def spliceSupportEquiv (e : L ↪ α) (labels : L ⊕ γ ≃ β) :
    L ⊕ (L ⊕ γ) ≃ enlargedSupport (Set.range e) β :=
  ((Equiv.ofInjective e e.injective).sumCongr labels).trans
    (enlargedSupportEquiv (Set.range e) β)

private noncomputable def spliceFixed (e : L ↪ α) (labels : L ⊕ γ ≃ β)
    (extra : PerfectPairing γ) : PerfectPairing (enlargedSupport (Set.range e) β) :=
  relabel (spliceSupportEquiv e labels) (splicePairing L extra)

private theorem spliceFixed_apply (e : L ↪ α) (labels : L ⊕ γ ≃ β)
    (extra : PerfectPairing γ) (x : L ⊕ (L ⊕ γ)) :
    (spliceFixed e labels extra).val (spliceSupportEquiv e labels x) =
      spliceSupportEquiv e labels (splicePartner extra x) := by
  rw [spliceFixed, relabel_apply, Equiv.symm_apply_apply]
  rfl

private theorem spliceFixed_iff (e : L ↪ α) (labels : L ⊕ γ ≃ β)
    (extra : PerfectPairing γ) (q : PerfectPairing (α ⊕ β)) :
    (∀ x : enlargedSupport (Set.range e) β, q.val x = ((spliceFixed e labels extra).val x).val) ↔
      (∀ a, q.val (Sum.inl (e a)) = Sum.inr (labels (Sum.inl a))) ∧
      (∀ b, q.val (Sum.inr (labels (Sum.inr b))) = Sum.inr (labels (Sum.inr (extra.val b)))) := by
  constructor
  · intro h
    constructor
    · intro a
      have h' := h (spliceSupportEquiv e labels (Sum.inl a))
      rw [spliceFixed_apply] at h'
      exact h'
    · intro b
      have h' := h (spliceSupportEquiv e labels (Sum.inr (Sum.inr b)))
      rw [spliceFixed_apply] at h'
      exact h'
  · rintro ⟨hOld, hNew⟩ x
    obtain ⟨x, rfl⟩ := (spliceSupportEquiv e labels).surjective x
    rw [spliceFixed_apply]
    rcases x with a | a | b
    · exact hOld a
    · change q.val (Sum.inr (labels (Sum.inl a))) = Sum.inl (e a)
      rw [← hOld a, q.involutive]
    · exact hNew b

variable {r : ℕ}

/-- The old pairings with the prescribed half-edge pairs. -/
abbrev MarkedOldPairings (e : Fin r × Bool ↪ α) :=
  {p : PerfectPairing α // ∀ j, p.val (e (j, false)) = e (j, true)}

/-- Pair the marked old stubs to their matching new labels. The remaining
new labels retain their specified auxiliary pairing. -/
abbrev SplicedPairings (e : L ↪ α) (labels : L ⊕ γ ≃ β) (extra : PerfectPairing γ) :=
  {q : PerfectPairing (α ⊕ β) //
    (∀ a, q.val (Sum.inl (e a)) = Sum.inr (labels (Sum.inl a))) ∧
    (∀ b, q.val (Sum.inr (labels (Sum.inr b))) = Sum.inr (labels (Sum.inr (extra.val b))))}

noncomputable def spliceMarkedEquiv (e : Fin r × Bool ↪ α)
    (labels : ((Fin r × Bool) ⊕ γ) ≃ β) (extra : PerfectPairing γ) :
    MarkedOldPairings e ≃ SplicedPairings e labels extra :=
  ((Equiv.subtypeEquivRight (prescribed_iff e)).symm.trans
    (enlargeCompletionsEquiv (prescribed e) (spliceFixed e labels extra))).trans
      (Equiv.subtypeEquivRight (spliceFixed_iff e labels extra))

theorem spliceMarkedEquiv_apply_unused (e : Fin r × Bool ↪ α)
    (labels : ((Fin r × Bool) ⊕ γ) ≃ β) (extra : PerfectPairing γ)
    (p : MarkedOldPairings e) {x : α} (hx : x ∉ Set.range e) :
    (spliceMarkedEquiv e labels extra p).val.val (Sum.inl x) = Sum.inl (p.val.val x) :=
  enlargeCompletionsEquiv_apply_unused (prescribed e) (spliceFixed e labels extra)
    ((Equiv.subtypeEquivRight (prescribed_iff e)).symm p) ⟨x, hx⟩

abbrev NewSurgeryStub := Fin 2 × Fin 5

/-- The first two marks go to vertex 0 and the next two to vertex 1.
The endpoint label selects one of the two assigned stub indices. -/
def surgeryLinkStub (a : Fin 4 × Bool) : NewSurgeryStub :=
  (⟨a.1.val / 2, by omega⟩, ⟨2 * (a.1.val % 2) + a.2.toNat, by
    rcases a with ⟨j, b⟩
    cases b <;> simp [Bool.toNat] <;> omega⟩)

private def surgeryStubLabel : ((Fin 4 × Bool) ⊕ Bool) → NewSurgeryStub
  | .inl a => surgeryLinkStub a
  | .inr b => (if b then 1 else 0, 4)

private theorem surgeryStubLabel_bijective : Function.Bijective surgeryStubLabel := by decide +kernel

/-- Index the eight link stubs and the two central stubs. -/
noncomputable def surgeryStubEquiv : ((Fin 4 × Bool) ⊕ Bool) ≃ NewSurgeryStub :=
  Equiv.ofBijective surgeryStubLabel surgeryStubLabel_bijective

@[simp]
theorem surgeryStubEquiv_link (a : Fin 4 × Bool) :
    surgeryStubEquiv (Sum.inl a) = surgeryLinkStub a := rfl

@[simp]
theorem surgeryStubEquiv_central (b : Bool) :
    surgeryStubEquiv (Sum.inr b) = (if b then 1 else 0, 4) := rfl

private def centralPair : PerfectPairing Bool :=
  ofInvolutive Bool.not (fun b => by cases b <;> rfl) (by decide)

/-- The nine prescribed links after the four-edge surgery. -/
abbrev MarkedNewPairings (e : Fin 4 × Bool ↪ α) :=
  {p : PerfectPairing (α ⊕ NewSurgeryStub) //
    (∀ a, p.val (Sum.inl (e a)) = Sum.inr (surgeryLinkStub a)) ∧
      p.val (Sum.inr (0, 4)) = Sum.inr (1, 4)}

private theorem centralPair_iff (e : Fin 4 × Bool ↪ α) (p : PerfectPairing (α ⊕ NewSurgeryStub)) :
    ((∀ a, p.val (Sum.inl (e a)) = Sum.inr (surgeryStubEquiv (Sum.inl a))) ∧
      (∀ b, p.val (Sum.inr (surgeryStubEquiv (Sum.inr b))) =
        Sum.inr (surgeryStubEquiv (Sum.inr (centralPair.val b))))) ↔
      (∀ a, p.val (Sum.inl (e a)) = Sum.inr (surgeryLinkStub a)) ∧
        p.val (Sum.inr (0, 4)) = Sum.inr (1, 4) := by
  constructor
  · exact fun h => ⟨h.1, h.2 false⟩
  · rintro ⟨hl, hc⟩
    refine ⟨hl, fun b => ?_⟩
    cases b
    · exact hc
    · change p.val (Sum.inr (1, 4)) = Sum.inr (0, 4)
      rw [← hc, p.involutive]

/-- Reversible four-edge surgery with the inserted half-edges labelled. -/
noncomputable def markedSurgeryEquiv (e : Fin 4 × Bool ↪ α) :
    MarkedOldPairings e ≃ MarkedNewPairings e :=
  (spliceMarkedEquiv e surgeryStubEquiv centralPair).trans
    (Equiv.subtypeEquivRight (centralPair_iff e))

theorem markedSurgeryEquiv_apply_unused (e : Fin 4 × Bool ↪ α)
    (p : MarkedOldPairings e) {x : α} (hx : x ∉ Set.range e) :
    (markedSurgeryEquiv e p).val.val (Sum.inl x) = Sum.inl (p.val.val x) :=
  spliceMarkedEquiv_apply_unused e surgeryStubEquiv centralPair p hx

theorem card_marked_surgery_eq (e : Fin 4 × Bool ↪ α) :
    Nat.card (MarkedOldPairings e) = Nat.card (MarkedNewPairings e) :=
  Nat.card_congr (markedSurgeryEquiv e)

/-- Counting marked pairings jointly with their ordered endpoint labels. -/
noncomputable def markedSurgeryWithLabelsEquiv :
    (Σ e : Fin 4 × Bool ↪ α, MarkedOldPairings e) ≃
      (Σ e : Fin 4 × Bool ↪ α, MarkedNewPairings e) :=
  Equiv.sigmaCongrRight markedSurgeryEquiv

/-- The two new vertices are linked at stub 4, and each other new stub
has an old partner. -/
abbrev SurgeryReadyPairings (α : Type*) :=
  {p : PerfectPairing (α ⊕ NewSurgeryStub) //
    p.val (Sum.inr (0, 4)) = Sum.inr (1, 4) ∧
      ∀ a, ∃ x, p.val (Sum.inr (surgeryLinkStub a)) = Sum.inl x}

private theorem partner_reversed {δ : Type*} (p : PerfectPairing δ) {x y : δ}
    (h : p.val x = y) : p.val y = x := h ▸ p.involutive x

private def forgetSurgeryLabels (p : Σ e : Fin 4 × Bool ↪ α, MarkedNewPairings e) :
    SurgeryReadyPairings α :=
  ⟨p.2.val, p.2.property.2, fun a => ⟨p.1 a, partner_reversed p.2.val (p.2.property.1 a)⟩⟩

private theorem forgetSurgeryLabels_bijective : Function.Bijective (forgetSurgeryLabels (α := α)) := by
  constructor
  · rintro ⟨e, p⟩ ⟨f, q⟩ h
    have hpq : p.val = q.val := congrArg Subtype.val h
    have hef : e = f := by
      ext a
      apply Sum.inl_injective
      apply p.val.val.injective
      exact (p.property.1 a).trans (hpq ▸ (q.property.1 a).symm)
    subst f
    have hsub : p = q := Subtype.ext hpq
    rw [hsub]
  · intro p
    classical
    let f (a : Fin 4 × Bool) : α := Classical.choose (p.property.2 a)
    have hf (a : Fin 4 × Bool) : p.val.val (Sum.inr (surgeryLinkStub a)) = Sum.inl (f a) :=
      Classical.choose_spec (p.property.2 a)
    let e : Fin 4 × Bool ↪ α := ⟨f, fun a b h => by
      have h' : surgeryLinkStub a = surgeryLinkStub b :=
        Sum.inr_injective (p.val.val.injective ((hf a).trans (h ▸ (hf b).symm)))
      exact Sum.inl_injective (surgeryStubEquiv.injective h')⟩
    exact ⟨⟨e, ⟨p.val, (fun a => partner_reversed p.val (hf a)), p.property.1⟩⟩, rfl⟩

/-- Every target pairing determines the ordered old endpoints uniquely. -/
noncomputable def recoverSurgeryLabelsEquiv :
    (Σ e : Fin 4 × Bool ↪ α, MarkedNewPairings e) ≃ SurgeryReadyPairings α :=
  Equiv.ofBijective forgetSurgeryLabels forgetSurgeryLabels_bijective

/-- The unmarked enlarged configurations correspond exactly to the old
configurations with ordered marked pairs. -/
noncomputable def surgeryReadyEquiv :
    (Σ e : Fin 4 × Bool ↪ α, MarkedOldPairings e) ≃ SurgeryReadyPairings α :=
  markedSurgeryWithLabelsEquiv.trans recoverSurgeryLabelsEquiv

/-- Append the two inserted vertices after the old labelled vertices. -/
def appendSurgeryStubEquiv (n : ℕ) :
    ((Fin n × Fin 5) ⊕ NewSurgeryStub) ≃ Fin (n + 2) × Fin 5 :=
  (Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 5)).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl _))

@[simp]
theorem appendSurgeryStubEquiv_old (n : ℕ) (a : Fin n × Fin 5) :
    appendSurgeryStubEquiv n (Sum.inl a) = (Fin.castAdd 2 a.1, a.2) := rfl

@[simp]
theorem appendSurgeryStubEquiv_new (n : ℕ) (a : NewSurgeryStub) :
    appendSurgeryStubEquiv n (Sum.inr a) = (Fin.natAdd n a.1, a.2) := rfl

def surgeryConfiguration (n : ℕ) :
    PerfectPairing ((Fin n × Fin 5) ⊕ NewSurgeryStub) ≃ Pairing (n + 2) :=
  (relabelEquiv (appendSurgeryStubEquiv n)).trans (Pairing.equivPerfect (n + 2)).symm

theorem surgeryConfiguration_partner (n : ℕ)
    (p : PerfectPairing ((Fin n × Fin 5) ⊕ NewSurgeryStub))
    (x : (Fin n × Fin 5) ⊕ NewSurgeryStub) :
    (surgeryConfiguration n p).partner (appendSurgeryStubEquiv n x) =
      appendSurgeryStubEquiv n (p.val x) := by
  let e := appendSurgeryStubEquiv n
  change (relabel e p).val (e x) = e (p.val x)
  rw [relabel_apply, e.symm_apply_apply]

abbrev MarkedOldConfigurations {n : ℕ} (e : Fin 4 × Bool ↪ Fin n × Fin 5) :=
  {p : Pairing n // ∀ j, p.partner (e (j, false)) = e (j, true)}

abbrev MarkedNewConfigurations {n : ℕ} (e : Fin 4 × Bool ↪ Fin n × Fin 5) :=
  {p : Pairing (n + 2) //
    (∀ a, p.partner (appendSurgeryStubEquiv n (Sum.inl (e a))) =
      appendSurgeryStubEquiv n (Sum.inr (surgeryLinkStub a))) ∧
      p.partner (appendSurgeryStubEquiv n (Sum.inr (0, 4))) =
        appendSurgeryStubEquiv n (Sum.inr (1, 4))}

/-- The marked surgery on the configuration types used by the probability law. -/
noncomputable def markedSurgeryConfigurationEquiv {n : ℕ} (e : Fin 4 × Bool ↪ Fin n × Fin 5) :
    MarkedOldConfigurations e ≃ MarkedNewConfigurations e := by
  refine (((Pairing.equivPerfect n).subtypeEquiv (fun _ => Iff.rfl)).trans
    (markedSurgeryEquiv e)).trans ((surgeryConfiguration n).subtypeEquiv fun p => ?_)
  change ((∀ a, p.val (Sum.inl (e a)) = Sum.inr (surgeryLinkStub a)) ∧
      p.val (Sum.inr (0, 4)) = Sum.inr (1, 4)) ↔
    ((∀ a, (surgeryConfiguration n p).partner (appendSurgeryStubEquiv n (Sum.inl (e a))) =
      appendSurgeryStubEquiv n (Sum.inr (surgeryLinkStub a))) ∧
      (surgeryConfiguration n p).partner (appendSurgeryStubEquiv n (Sum.inr (0, 4))) =
        appendSurgeryStubEquiv n (Sum.inr (1, 4)))
  simp only [surgeryConfiguration_partner, Equiv.apply_eq_iff_eq]

theorem markedSurgeryConfigurationEquiv_apply_unused {n : ℕ} (e : Fin 4 × Bool ↪ Fin n × Fin 5)
    (p : MarkedOldConfigurations e) {x : Fin n × Fin 5} (hx : x ∉ Set.range e) :
    (markedSurgeryConfigurationEquiv e p).val.partner (appendSurgeryStubEquiv n (Sum.inl x)) =
      appendSurgeryStubEquiv n (Sum.inl (p.val.partner x)) := by
  let old : MarkedOldPairings e := ⟨Pairing.equivPerfect n p.val, p.property⟩
  change (surgeryConfiguration n (markedSurgeryEquiv e old).val).partner
    (appendSurgeryStubEquiv n (Sum.inl x)) = _
  rw [surgeryConfiguration_partner, markedSurgeryEquiv_apply_unused e old hx]
  rfl


/-- The enlarged labelled pairing has the fixed central edge and all eight external links. -/
abbrev ReadyConfigurations (n : ℕ) :=
  {q : Pairing (n + 2) //
    q.partner (appendSurgeryStubEquiv n (Sum.inr (0, 4))) =
      appendSurgeryStubEquiv n (Sum.inr (1, 4)) ∧
    ∀ a, ∃ x, q.partner (appendSurgeryStubEquiv n (Sum.inr (surgeryLinkStub a))) =
      appendSurgeryStubEquiv n (Sum.inl x)}

private def readyConfigurationRelabel (n : ℕ) : SurgeryReadyPairings (Fin n × Fin 5) ≃
    ReadyConfigurations n := by
  refine (surgeryConfiguration n).subtypeEquiv fun p => ?_
  simp only [surgeryConfiguration_partner, Equiv.apply_eq_iff_eq]

/-- Recover the four ordered old edges and their endpoint labels from the new pairing. -/
noncomputable def surgeryReadyConfigurationEquiv (n : ℕ) :
    (Σ e : Fin 4 × Bool ↪ Fin n × Fin 5, MarkedOldConfigurations e) ≃ ReadyConfigurations n :=
  ((Equiv.sigmaCongrRight fun _ => (Pairing.equivPerfect n).subtypeEquiv (fun _ => Iff.rfl)).trans
    surgeryReadyEquiv).trans (readyConfigurationRelabel n)

@[simp]
theorem surgeryReadyConfigurationEquiv_apply {n : ℕ} (e : Fin 4 × Bool ↪ Fin n × Fin 5)
    (p : MarkedOldConfigurations e) :
    (surgeryReadyConfigurationEquiv n ⟨e, p⟩).val = (markedSurgeryConfigurationEquiv e p).val := rfl

end PerfectPairing

end OpenProblems.QEDE060
