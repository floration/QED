import Solutions.QEDE060.CenteredConfigurationLimits
import Solutions.QEDE060.SurgeryProbabilityTransfer

/-!
# The residue-two configuration limit
-/

open Filter
open scoped Topology

namespace OpenProblems.QEDE060

open CentralEdgeConditioning SurgeryExceptional PerfectPairing

private def centralStub (n : ℕ) (b : Bool) : Fin (n + 2) × Fin 5 :=
  appendSurgeryStubEquiv n (Sum.inr ((if b then 1 else 0), 4))

private def oneCentralLabel (n : ℕ) : Labels (n + 2) 1 :=
  ⟨fun z => centralStub n z.2, by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hb : b = c := by
      cases b <;> cases c
      · rfl
      · have hv := congrArg Fin.val h
        simp [centralStub, Fin.val_natAdd] at hv
      · have hv := congrArg Fin.val h
        simp [centralStub, Fin.val_natAdd] at hv
      · rfl
    exact Prod.ext (Subsingleton.elim i j) hb⟩

private theorem contains_oneCentral_iff (n : ℕ) (p : Pairing (n+2)) :
    Contains (oneCentralLabel n) p ↔ p.partner (centralStub n false) = centralStub n true := by
  exact ⟨fun h => h 0, fun h _ => h⟩

private def centeredOneEquiv (n : ℕ) (S : Set (Pairing (n+2))) :
    {q : CenteredPairings (Fin n × Fin 5) // (centeredConfigurationEquiv n q).val ∈ S} ≃
      {p : Pairing (n+2) // p ∈ S ∧ Contains (oneCentralLabel n) p} := by
  let e : {q : CenteredConfigurations n // q.val ∈ S} ≃
      {p : Pairing (n+2) // p ∈ S ∧ Contains (oneCentralLabel n) p} := {
      toFun := fun q => ⟨q.val.val, q.property, (contains_oneCentral_iff n _).mpr q.val.property⟩
      invFun := fun p => ⟨⟨p.val, (contains_oneCentral_iff n _).mp p.property.2⟩, p.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((centeredConfigurationEquiv n).subtypeEquiv (fun _ => Iff.rfl)).trans e

private theorem centeredFraction_badOne_eq (n : ℕ) :
    centeredFraction (oneCentralLabel n) (badSimple (n+2)) = uniformEventFraction (badCentered n) := by
  unfold centeredFraction labelledCount uniformEventFraction
  let e : {q : CenteredPairings (Fin n × Fin 5) // (centeredConfigurationEquiv n q).val ∈ (Set.univ : Set (Pairing (n+2)))} ≃
      CenteredPairings (Fin n × Fin 5) := Equiv.subtypeUnivEquiv (fun _ => Set.mem_univ _)
  rw [← Nat.card_congr (centeredOneEquiv n (badSimple (n+2))), ← Nat.card_congr (centeredOneEquiv n Set.univ),
    Nat.card_congr e, ← Nat.card_coe_set_eq]
  rfl

/-- The expected marked-colouring limit on orders `6*m` implies the simple
3-colourability limit on orders `6*m+2`. -/
theorem tendsto_col3Prob_add_two_of_badFourMarked
    (hMarked : Tendsto (fun m => uniformEventFraction (badFourMarked (6*m))) atTop (𝓝 0)) :
    Tendsto (fun m => col3Prob (6*m+2)) atTop (𝓝 1) := by
  have hOrder (m : ℕ) : 6*m+2 = 2*(3*m+1) := by omega
  have hk : Tendsto (fun m : ℕ => 3*m+1) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m hm => by omega)
  apply tendsto_col3Prob_of_centered_even hOrder hk (fun m => oneCentralLabel (6*m))
  simp_rw [centeredFraction_badOne_eq]
  have he : Tendsto (fun m : ℕ => (204 : ℝ) / (10 * (m : ℝ) + 7)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h₃ : Tendsto (fun m : ℕ => 3*m) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m hm => by omega)
  have he' := (he.comp h₃).add hMarked
  simp only [add_zero] at he'
  apply squeeze_zero' (.of_forall fun m => by unfold uniformEventFraction; positivity) _ he'
  refine .of_forall fun m => ?_
  have h := fraction_badCentered_le_markedFraction (3*m)
  rwa [show 2*(3*m) = 6*m by omega] at h

end OpenProblems.QEDE060
