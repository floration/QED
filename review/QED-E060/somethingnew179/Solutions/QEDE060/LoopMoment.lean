import Solutions.QEDE060.PairingPrescribed
import Solutions.QEDE060.PairingSimplicity

/-!
# The first loop moment in the configuration model

A vertex has ten possible loop pairs. A given pair has probability
the reciprocal of the number of other half-edges. Double counting gives
the exact mean.
-/

namespace OpenProblems.QEDE060

namespace Pairing

private abbrev SlotPair := {ij : Fin 5 × Fin 5 // ij.1 < ij.2}
private abbrev LoopLabel (n : ℕ) := Fin n × SlotPair

private def realizesLoop {n : ℕ} (p : Pairing n) (x : LoopLabel n) : Prop :=
  p.partner (x.1,x.2.val.1) = (x.1,x.2.val.2)

private def loopEquiv {n : ℕ} (p : Pairing n) :
    p.loopEvents ≃ {x : LoopLabel n // realizesLoop p x} where
  toFun x := ⟨(x.val.1, ⟨(x.val.2,(p.partner x).2), x.property.2⟩),
    Prod.ext x.property.1 rfl⟩
  invFun x := ⟨(x.val.1,x.val.2.val.1), by
    have hx : p.partner (x.val.1,x.val.2.val.1) = (x.val.1,x.val.2.val.2) := x.property
    have hfirst : p.mateVertex x.val.1 x.val.2.val.1 = x.val.1 := congrArg Prod.fst hx
    have hsecond : x.val.2.val.1 < (p.partner (x.val.1,x.val.2.val.1)).2 := by
      rw [hx]
      exact x.val.2.property
    exact ⟨hfirst,hsecond⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv x := by
    rcases x with ⟨⟨u, ⟨⟨i,j⟩, hij⟩⟩, hx⟩
    apply Subtype.ext
    have h : (p.partner (u,i)).2 = j := congrArg Prod.snd hx
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Prod.ext rfl h

private theorem loop_ncard_eq {n : ℕ} (p : Pairing n) :
    p.loopEvents.ncard = {x : LoopLabel n | realizesLoop p x}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (loopEquiv p)

private def singleEmbedding {α : Type*} (x y : α) (h : x ≠ y) : Fin 1 × Bool ↪ α :=
  ⟨fun a => if a.2 then y else x, by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hij : i = j := Subsingleton.elim _ _
    cases b <;> cases c <;> simp_all⟩

/-- A specified pair occurs with probability one over the number of other half-edges. -/
theorem fraction_single (m : ℕ) (hm : 1 ≤ m) {a b : Fin (2 * m) × Fin 5} (hab : a ≠ b) :
    pairingFraction {p : Pairing (2 * m) | p.partner a = b} = (10 * (m : ℝ) - 1)⁻¹ := by
  let e := singleEmbedding a b hab
  have hs : {p : Pairing (2 * m) | p.partner a = b} =
      {p : Pairing (2 * m) | ∀ j, p.partner (e (j,false)) = e (j,true)} := by
    ext p
    change (p.partner a = b) ↔ (∀ _ : Fin 1, p.partner a = b)
    exact ⟨fun h _ => h, fun h => h 0⟩
  rw [hs, fraction_prescribed m 1 e (by omega), Finset.range_one, Finset.prod_singleton]
  have hnat : (5 * m - 1 : ℕ) + 1 = 5 * m := by omega
  have hcast : ((5 * m - 1 : ℕ) : ℝ) + 1 = 5 * (m : ℝ) := by exact_mod_cast hnat
  congr 1
  simp only [Nat.cast_zero, add_zero]
  linarith

open Classical in
private theorem cast_ncard_eq_indicator_sum {α : Type*} [Fintype α] (s : Set α) :
    (s.ncard : ℝ) = ∑ a, if a ∈ s then 1 else 0 := by
  classical
  have hfilter : s.toFinset = Finset.univ.filter (fun a => a ∈ s) := by
    ext a
    simp
  rw [Set.ncard_eq_toFinset_card', hfilter, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> norm_num

theorem sum_ncard_comm {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) :
    (∑ a, ({b : β | R a b}.ncard : ℝ)) = ∑ b, ({a : α | R a b}.ncard : ℝ) := by
  classical
  simp_rw [cast_ncard_eq_indicator_sum, Set.mem_ofPred_eq]
  exact Finset.sum_comm

/-- Uniform mean of the number of loops in a configuration. -/
noncomputable def meanLoopCount (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (p.loopEvents.ncard : ℝ)) / Fintype.card (Pairing n)

/-- Exact first loop moment, which tends to the paper's Poisson mean of two. -/
theorem meanLoopCount_even (m : ℕ) (hm : 1 ≤ m) :
    meanLoopCount (2 * m) = (20 * (m : ℝ)) / (10 * (m : ℝ) - 1) := by
  classical
  unfold meanLoopCount
  simp_rw [loop_ncard_eq]
  rw [sum_ncard_comm realizesLoop, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  change (∑ x : LoopLabel (2 * m), pairingFraction {p | realizesLoop p x}) = _
  calc
    _ = ∑ _ : LoopLabel (2 * m), (10 * (m : ℝ) - 1)⁻¹ := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change pairingFraction {p | p.partner (x.1,x.2.val.1) = (x.1,x.2.val.2)} = _
      exact fraction_single m hm (fun h => x.2.property.ne (congrArg Prod.snd h))
    _ = _ := by
      have hslots : Fintype.card SlotPair = 10 := by decide
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Fintype.card_fin, hslots, Nat.cast_mul, Nat.cast_ofNat]
      ring


open Filter Topology

/-- The expected number of loops tends to two. -/
theorem tendsto_meanLoopCount_even :
    Tendsto (fun m : ℕ => meanLoopCount (2 * m)) atTop (𝓝 2) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden := (tendsto_const_nhds (x := (10 : ℝ))).sub hinv
  have hlim : Tendsto (fun m : ℕ => 20 / (10 - (m : ℝ)⁻¹)) atTop (𝓝 2) := by
    convert (tendsto_const_nhds (x := (20 : ℝ))).div hden (by norm_num) using 1 <;> first | rfl | norm_num
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  rw [meanLoopCount_even m hm]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (m : ℝ) ≠ 0 := by linarith
  have hden₀ : 10 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hden' : 10 - (m : ℝ)⁻¹ = (10 * (m : ℝ) - 1) / m := by
    field_simp
  rw [hden']
  field_simp [hm₀,hden₀]

end Pairing

end OpenProblems.QEDE060
