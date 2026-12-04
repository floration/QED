import Solutions.QEDE060.CenteredConfigurationLimits
import Solutions.QEDE060.DoubleSurgeryProbabilityTransfer

/-!
# The residue-four configuration limit
-/

open Filter
open scoped Topology

namespace OpenProblems.QEDE060

open CentralEdgeConditioning SurgeryExceptional

private noncomputable def twoCentralLabels (n : ℕ) : Labels (n + 4) 2 :=
  ⟨fun z => DoubleSurgery.appendDoubleStubEquiv n (Sum.inr z), by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    change (DoubleSurgery.appendDoubleStubEquiv n (Sum.inr (i,b))).1 =
      (DoubleSurgery.appendDoubleStubEquiv n (Sum.inr (j,c))).1 at h
    rw [DoubleSurgery.appendDoubleStubEquiv_central,DoubleSurgery.appendDoubleStubEquiv_central] at h
    have hv := congrArg Fin.val h
    change n + 2 * i.val + b.toNat = n + 2 * j.val + c.toNat at hv
    have hb (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
    have hij : i = j := Fin.ext (by have := hb b; have := hb c; omega)
    have hbc : b = c := by
      subst j
      cases b <;> cases c <;> simp [Bool.toNat] at hv ⊢
    exact Prod.ext hij hbc⟩

private noncomputable def centeredTwoEquiv (n : ℕ) (S : Set (Pairing (n+4))) :
    {q : DoubleSurgery.CenteredPairings n // (DoubleSurgery.centeredConfigurationEquiv n q).val ∈ S} ≃
      {p : Pairing (n+4) // p ∈ S ∧ Contains (twoCentralLabels n) p} := by
  let e : {q : DoubleSurgery.CenteredConfigurations n // q.val ∈ S} ≃
      {p : Pairing (n+4) // p ∈ S ∧ Contains (twoCentralLabels n) p} :=
    ⟨fun q => ⟨q.val.val,q.property,q.val.property⟩,
      fun p => ⟨⟨p.val,p.property.2⟩,p.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  exact ((DoubleSurgery.centeredConfigurationEquiv n).subtypeEquiv (fun _ => Iff.rfl)).trans e

private theorem centeredFraction_badTwo_eq (n : ℕ) :
    centeredFraction (twoCentralLabels n) (badSimple (n+4)) =
      uniformEventFraction (DoubleSurgery.badCentered n) := by
  unfold centeredFraction labelledCount uniformEventFraction
  let e : {q : DoubleSurgery.CenteredPairings n // (DoubleSurgery.centeredConfigurationEquiv n q).val ∈
      (Set.univ : Set (Pairing (n+4)))} ≃ DoubleSurgery.CenteredPairings n :=
    Equiv.subtypeUnivEquiv (fun _ => Set.mem_univ _)
  rw [← Nat.card_congr (centeredTwoEquiv n (badSimple (n+4))),
    ← Nat.card_congr (centeredTwoEquiv n Set.univ),Nat.card_congr e,← Nat.card_coe_set_eq]
  rfl

/-- Vanishing failure for eight ordered marks at order `6*m` implies the simple
3-colourability limit at order `6*m+4`. -/
theorem tendsto_col3Prob_add_four_of_badEightMarked
    (hMarked : Tendsto (fun m => uniformEventFraction (DoubleSurgery.badFullMarked (6*m))) atTop (𝓝 0)) :
    Tendsto (fun m => col3Prob (6*m+4)) atTop (𝓝 1) := by
  have hOrder (m : ℕ) : 6*m+4 = 2*(3*m+2) := by omega
  have hk : Tendsto (fun m : ℕ => 3*m+2) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m hm => by omega)
  apply tendsto_col3Prob_of_centered_even hOrder hk (fun m => twoCentralLabels (6*m))
  simp_rw [centeredFraction_badTwo_eq]
  have he : Tendsto (fun m : ℕ => (1328 : ℝ) / (10 * (m : ℝ) + 15)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h₃ : Tendsto (fun m : ℕ => 3*m) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m hm => by omega)
  have he' := (he.comp h₃).add hMarked
  simp only [add_zero] at he'
  apply squeeze_zero' (.of_forall fun m => by unfold uniformEventFraction; positivity) _ he'
  refine .of_forall fun m => ?_
  have h := DoubleSurgery.fraction_badCentered_le_markedFraction (3*m)
  rwa [show 2*(3*m) = 6*m by omega] at h

end OpenProblems.QEDE060
