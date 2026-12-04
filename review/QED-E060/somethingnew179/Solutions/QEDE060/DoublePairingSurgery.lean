import Solutions.QEDE060.PairingSurgeryGraph

/-!
# Two labelled insertions on disjoint marks

The second inverse surgery recovers its marks and the intermediate pairing.
The first inverse then recovers the first marks and the original pairing.
-/

namespace OpenProblems.QEDE060

open PerfectPairing

variable {n : ℕ}

/-- Eight marked pairs split into two ordered groups of four. -/
abbrev EightMarkedConfigurations (n : ℕ) :=
  {s : FourMarkedConfigurations n × (Fin 4 × Bool ↪ Fin n × Fin 5) //
    (∀ j, s.1.2.val.partner (s.2 (j, false)) = s.2 (j, true)) ∧
      Disjoint (Set.range s.1.1) (Set.range s.2)}

/-- Insert the second pair of vertices after the first pair, preserving the
labels of all old vertices and of the intermediate added vertices. -/
noncomputable def doubleConfigurationSurgery (s : EightMarkedConfigurations n) :
    ReadyConfigurations (n + 2) :=
  surgeryReadyConfigurationEquiv (n + 2)
    ⟨liftConfigurationMarks s.val.2,
      carryMarkedConfiguration s.val.1.2 s.property.1 s.property.2⟩

private theorem liftConfigurationMarks_injective (n : ℕ) :
    Function.Injective (liftConfigurationMarks (n := n)) := by
  intro e f h
  apply Function.Embedding.ext
  intro a
  apply Sum.inl_injective
  apply (appendSurgeryStubEquiv n).injective
  exact congrArg (fun e : Fin 4 × Bool ↪ Fin (n + 2) × Fin 5 => e a) h

/-- Recover both ordered groups of marks and the input configuration uniquely. -/
theorem doubleConfigurationSurgery_injective (n : ℕ) :
    Function.Injective (doubleConfigurationSurgery (n := n)) := by
  intro s t h
  have hmid := (surgeryReadyConfigurationEquiv (n + 2)).injective h
  have h₁ : s.val.1 = t.val.1 := by
    apply (surgeryReadyConfigurationEquiv n).injective
    apply Subtype.ext
    have hp := congrArg (fun x : FourMarkedConfigurations (n + 2) => x.2.val) hmid
    change (markedSurgeryConfigurationEquiv s.val.1.1 s.val.1.2).val =
      (markedSurgeryConfigurationEquiv t.val.1.1 t.val.1.2).val at hp
    rcases s with ⟨⟨⟨e, p⟩, f⟩, hs⟩
    rcases t with ⟨⟨⟨e', p'⟩, f'⟩, ht⟩
    simpa only [surgeryReadyConfigurationEquiv_apply] using hp
  have h₂ : s.val.2 = t.val.2 :=
    liftConfigurationMarks_injective n (congrArg Sigma.fst hmid)
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- Restricting to the image yields an exact bijection for the two insertions. -/
noncomputable def doubleConfigurationSurgeryEquiv (n : ℕ) :
    EightMarkedConfigurations n ≃ Set.range (doubleConfigurationSurgery (n := n)) :=
  Equiv.ofInjective _ (doubleConfigurationSurgery_injective n)

/-- One colouring with the prescribed transitions on all eight marks suffices
for the enlarged graph. -/
def EightMarkedColourable (s : EightMarkedConfigurations n) : Prop :=
  ∃ G : SimpleGraph (Fin n), s.val.1.2.val.Realizes G ∧ IsFiveRegular G ∧
    ∃ c : G.Coloring (Fin 3), (configurationMarks s.val.1.1).HasColours c ∧
      (configurationMarks s.val.2).HasColours c

/-- Exact colouring transfer for the residue-four configuration. -/
theorem doubleConfigurationSurgery_mem_colourablePairings (s : EightMarkedConfigurations n)
    (hd₁ : (configurationMarks s.val.1.1).Disjoint)
    (hd₂ : (configurationMarks s.val.2).Disjoint) (hc : EightMarkedColourable s) :
    (doubleConfigurationSurgery s).val ∈ colourablePairings (n + 2 + 2) := by
  obtain ⟨G, hG, hreg, c, hc₁, hc₂⟩ := hc
  unfold doubleConfigurationSurgery
  rw [surgeryReadyConfigurationEquiv_apply]
  exact twoConfigurationSurgeries_mem_colourablePairings s.val.1.2 s.property.1 s.property.2
    hG hreg hd₁ hd₂ hc₁ hc₂

end OpenProblems.QEDE060
