import Solutions.QEDE060.CycleTransition
import Solutions.QEDE060.TiltedDisjointCycles

/-!
# Transfer-matrix expansion for the rainbow cycle contribution
-/

open scoped BigOperators

namespace OpenProblems.QEDE060.CycleTransition

open Rainbow

private def pathWeight {α : Type*} (A : Matrix α α ℝ) {k : ℕ}
    (a : α) (w : Fin k → α) (b : α) : ℝ :=
  let v : Fin (k+1) → α := Fin.cons a w
  (∏ i : Fin k, A (v i.castSucc) (w i)) * A (v (Fin.last k)) b

private theorem pathWeight_cons {α : Type*} (A : Matrix α α ℝ) {k : ℕ}
    (a x : α) (w : Fin k → α) (b : α) :
    pathWeight A a (Fin.cons x w) b = A a x * pathWeight A x w b := by
  simp only [pathWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.castSucc_zero,
    Fin.castSucc_succ,Fin.cons_succ,Fin.cons_last,mul_assoc]

private theorem pow_eq_pathSum {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (k : ℕ) (a b : α) :
    (A^(k+1)) a b = ∑ w : Fin k → α, pathWeight A a w b := by
  induction k generalizing a with
  | zero => simp [pathWeight,Fin.last_zero]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp_rw [ih,Finset.mul_sum,← pathWeight_cons]
    rw [← Fintype.sum_prod_type (fun z : α × (Fin k → α) => pathWeight A a (Fin.cons z.1 z.2) b)]
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => α)) _ _ (fun _ => rfl)

private theorem rotate_castSucc {k : ℕ} (i : Fin k) : finRotate (k+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

private theorem closedWeight_cons {α : Type*} (A : Matrix α α ℝ) {k : ℕ}
    (a : α) (w : Fin k → α) :
    let v : Fin (k+1) → α := Fin.cons a w
    (∏ i : Fin (k+1), A (v i) (v (finRotate (k+1) i))) = pathWeight A a w a := by
  dsimp only
  simp only [Fin.prod_univ_castSucc,rotate_castSucc,finRotate_last,Fin.cons_zero,Fin.cons_succ,pathWeight]

/-- A matrix power trace sums the weights of rooted closed state words. -/
theorem trace_pow_eq_closedSum {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (k : ℕ) :
    Matrix.trace (A^(k+1)) = ∑ w : Fin (k+1) → α,
      ∏ i : Fin (k+1), A (w i) (w (finRotate (k+1) i)) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => α)
  let g (w : Fin (k+1) → α) : ℝ := ∏ i : Fin (k+1), A (w i) (w (finRotate (k+1) i))
  calc
    _ = ∑ a : α, ∑ w : Fin k → α, g (e (a,w)) := by
      simp only [Matrix.trace,Matrix.diag,pow_eq_pathSum,g,e,← closedWeight_cons]
      rfl
    _ = ∑ z : α × (Fin k → α), g (e z) :=
      (Fintype.sum_prod_type (fun z : α × (Fin k → α) => g (e z))).symm
    _ = _ := Fintype.sum_equiv e _ g (fun _ => rfl)

private noncomputable def pairEquiv : Fin 6 ≃ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  Equiv.ofBijective (fun i => ⟨colourPair i,(by decide : ∀ i, (colourPair i).1 ≠ (colourPair i).2) i⟩)
    (by decide)

private def CompatibleWord {ι : Type*} (σ : Equiv.Perm ι) (w : ι → Fin 6) : Prop :=
  ∀ i, (colourPair (w i)).2 = (colourPair (w (σ i))).1

private noncomputable def wordEquiv {ι : Type*} (σ : Equiv.Perm ι) :
    {w : ι → Fin 6 // CompatibleWord σ w} ≃ {c : ι → Fin 3 // ProperCycleColour σ c} where
  toFun w := ⟨fun i => (colourPair (w.val i)).1,fun i => by
    change (colourPair (w.val (σ i))).1 ≠ (colourPair (w.val i)).1
    rw [← w.property i]
    exact (pairEquiv (w.val i)).property.symm⟩
  invFun c := by
    let pairs (i : ι) : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
      ⟨(c.val i,c.val (σ i)),(c.property i).symm⟩
    refine ⟨fun i => pairEquiv.symm (pairs i),fun i => ?_⟩
    change (pairEquiv (pairEquiv.symm (pairs i))).val.2 =
      (pairEquiv (pairEquiv.symm (pairs (σ i)))).val.1
    simp only [Equiv.apply_symm_apply]
    rfl
  left_inv w := by
    apply Subtype.ext
    funext i
    apply pairEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl (w.property i).symm)
  right_inv c := by
    apply Subtype.ext
    funext i
    change (pairEquiv (pairEquiv.symm ⟨(c.val i,c.val (σ i)),(c.property i).symm⟩)).val.1 = c.val i
    simp

private theorem sum_transition_eq_sum_colour {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (∑ w : ι → Fin 6, ∏ i, (8 : ℝ) * transition (w i) (w (σ i))) =
      colourWordSum σ := by
  classical
  rw [colourWordSum_eq]
  let f (w : ι → Fin 6) : ℝ := ∏ i, (8 : ℝ) * transition (w i) (w (σ i))
  have hz (w : ι → Fin 6) (h : ¬CompatibleWord σ w) : f w = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [transition_apply,if_neg hi,mul_zero])
  change (∑ w, f w) = _
  have hFilter : (∑ w, f w) = ∑ w ∈ Finset.univ.filter (CompatibleWord σ), f w := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs with h
    · rfl
    · exact hz w h
  rw [hFilter,Finset.sum_subtype (p := CompatibleWord σ) _ (fun w => by simp) f]
  apply Fintype.sum_equiv (wordEquiv σ)
  intro w
  let c := (wordEquiv σ) w
  change f w.val = ∏ i, (if c.val (σ.symm i) = c.val (σ i) then 28/15 else 32/15 : ℝ)
  rw [← Equiv.prod_comp σ (fun i => (if c.val (σ.symm i) = c.val (σ i) then 28/15 else 32/15 : ℝ))]
  apply Finset.prod_congr rfl
  intro i _
  rw [transition_apply,if_pos (w.property i),(w.property (σ i)),Equiv.symm_apply_apply]
  change 8 * (if c.val i = c.val (σ (σ i)) then 7/30 else 8/30) = _
  split <;> norm_num

/-- The rooted colour sum for a single positive cycle is its corrected cycle rate times twice its length. -/
theorem colourSum_single (k : ℕ) (hk : 0 < k) :
    colourWordSum (finRotate k) = (4 : ℝ)^k * (1 + cycleShift k) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  calc
    _ = ∑ w : Fin (j+1) → Fin 6, ∏ i, (8 : ℝ) * transition (w i) (w (finRotate (j+1) i)) :=
      (sum_transition_eq_sum_colour (finRotate (j+1))).symm
    _ = (8 : ℝ)^(j+1) * Matrix.trace (transition^(j+1)) := by
      rw [trace_pow_eq_closedSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by
      rw [trace_transition_pow,← mul_assoc,← mul_pow]
      norm_num

private def familyWordEquiv {ι : Type*} (length : ι → ℕ) :
    {c : (Σ j, Fin (length j)) → Fin 3 // ProperCycleColour (CycleWitness.familyRotation length) c} ≃
      (∀ j, {c : Fin (length j) → Fin 3 // ProperCycleColour (finRotate (length j)) c}) where
  toFun c := fun j => ⟨fun i => c.val ⟨j,i⟩,fun i => c.property ⟨j,i⟩⟩
  invFun w := ⟨fun i => (w i.1).val i.2,fun i => (w i.1).property i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem colourSum_family {ι : Type*} [Fintype ι] (length : ι → ℕ) (hLength : ∀ j, 0 < length j) :
    colourWordSum (CycleWitness.familyRotation length) =
      ∏ j, (4 : ℝ)^length j * (1 + cycleShift (length j)) := by
  classical
  have h (j : ι) := (colourSum_single (length j) (hLength j)).symm
  simp_rw [h]
  simp_rw [colourWordSum_eq]
  let f (j : ι) (c : {c : Fin (length j) → Fin 3 // ProperCycleColour (finRotate (length j)) c}) : ℝ :=
    ∏ i, (if c.val ((finRotate (length j)).symm i) = c.val (finRotate (length j) i) then 28/15 else 32/15)
  change _ = ∏ j, ∑ c, f j c
  rw [Fintype.prod_sum f]
  apply Fintype.sum_equiv (familyWordEquiv length)
  intro c
  rw [Fintype.prod_sigma]
  rfl

end OpenProblems.QEDE060.CycleTransition

namespace OpenProblems.QEDE060.CycleWitness

open Filter CycleTransition
open scoped Topology

/-- Disjoint marked-cycle moments of the original rainbow-weighted law. -/
theorem tendsto_tilted_meanDisjointCount {ι : Type*} [Fintype ι]
    (length : ι → ℕ) (hLength : ∀ j, 0 < length j) :
    Tendsto (fun m => (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p *
      (disjointCount p length hLength : ℝ))) atTop
        (𝓝 (∏ j, cycleRate (length j) * (1 + cycleShift (length j)))) := by
  classical
  let d : ℝ := ((∏ j, 2 * length j : ℕ) : ℝ)
  have hd : d ≠ 0 := by
    dsimp only [d]
    exact_mod_cast (Finset.prod_pos (fun j (_ : j ∈ Finset.univ) =>
      Nat.mul_pos (by decide : 0 < 2) (hLength j))).ne'
  have h := (tendsto_tilted_meanRooted (familyRotation length)).div_const d
  rw [colourSum_family length hLength] at h
  have hl : (∏ j, (4 : ℝ)^length j * (1 + cycleShift (length j))) / d =
      ∏ j, cycleRate (length j) * (1 + cycleShift (length j)) := by
    unfold d cycleRate
    simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [hl] at h
  apply h.congr'
  filter_upwards with m
  change ((∑ p : Pairing (6*m), (Pairing.experimentMulSix m).mass p *
    (Pairing.normalizedRainbow m p * (rootedCount (familyRotation length) p : ℝ))) / d) =
    ∑ p : Pairing (6*m), (Pairing.experimentMulSix m).mass p *
      (Pairing.normalizedRainbow m p * (disjointCount p length hLength : ℝ))
  simp_rw [rootedCount_family_eq _ _ hLength,Nat.cast_mul]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  change (_ * (_ * (d * _))) * d⁻¹ = _
  field_simp [hd]

end OpenProblems.QEDE060.CycleWitness
