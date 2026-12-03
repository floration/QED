import Mathlib.Tactic.FieldSimp
import Solutions.QEDE060.SpectralLatticeLinear

/-!
# Real spectral densities in free coordinates

The original 24 equations hold exactly when the reduced system holds. The
right-hand side for the densities is the integer target evaluated at 1/6.
-/

open Matrix

namespace QEDE060.SpectralLattice

def realLeftMass (x : Column → ℝ) (i : Fin 3) : ℝ :=
  ∑ c, (leftCoefficient i c : ℝ) * x c

def realRightMass (x : Column → ℝ) (j : Fin 3) : ℝ :=
  ∑ c, (rightCoefficient j c : ℝ) * x c

def realReciprocalMass (x : Column → ℝ) (e : Fin 18) : ℝ :=
  ∑ c, (reciprocalCoefficient e c : ℝ) * x c

def realUpperMass (x : Column → ℝ) : ℝ :=
  ∑ c, (upperCoefficient c : ℝ) * x c

private theorem leftCoefficient_sum_all : ∀ c : Column, (∑ i, leftCoefficient i c) = 1 := by
  decide +kernel

private theorem rightCoefficient_sum_all : ∀ c : Column, (∑ j, rightCoefficient j c) = 1 := by
  decide +kernel

private theorem realLeftMass_sum (x : Column → ℝ) : (∑ i, realLeftMass x i) = ∑ c, x c := by
  simp only [realLeftMass]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Int.cast_sum, leftCoefficient_sum_all, Int.cast_one, one_mul]

private theorem realRightMass_sum (x : Column → ℝ) : (∑ j, realRightMass x j) = ∑ c, x c := by
  simp only [realRightMass]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Int.cast_sum, rightCoefficient_sum_all, Int.cast_one, one_mul]

theorem realUpperMass_relation (x : Column → ℝ) :
    (∑ e, realReciprocalMass x e) + 2 * realUpperMass x = 5 * ∑ c, x c := by
  simp only [realReciprocalMass, realUpperMass]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul, ← mul_assoc, ← add_mul, ← Int.cast_sum]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (upperCoefficient_relation c)
  push_cast at h
  rw [← Int.cast_sum] at h
  rw [h]

private theorem realRightMass_last {m : ℝ} {x : Column → ℝ}
    (hl : ∀ i, realLeftMass x i = 2 * m)
    (hr : ∀ j : Fin 2, realRightMass x j.castSucc = 2 * m) :
    realRightMass x (Fin.last 2) = 2 * m := by
  have he := (realRightMass_sum x).trans (realLeftMass_sum x).symm
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at he
  simp only [hr, hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  norm_num at he
  linarith

private theorem realReciprocalMass_last {m : ℝ} {x : Column → ℝ}
    (hl : ∀ i, realLeftMass x i = 2 * m)
    (he : ∀ e : Fin 17, realReciprocalMass x e.castSucc = 0)
    (hu : realUpperMass x = 15 * m) :
    realReciprocalMass x (Fin.last 17) = 0 := by
  have h := realUpperMass_relation x
  rw [← realLeftMass_sum x, Fin.sum_univ_castSucc] at h
  simp only [hl, he, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

/-- All 24 original rows over the real numbers with margin (2m). -/
def RealRawConstraints (m : ℝ) (x : Column → ℝ) : Prop :=
  (∀ i, realLeftMass x i = 2 * m) ∧ (∀ j, realRightMass x j = 2 * m) ∧
    (∀ e, realReciprocalMass x e = 0)

set_option maxHeartbeats 1500000 in
/-- The balanced fibre is unchanged by the integer row replacement. -/
theorem real_reduced_iff_raw (m : ℝ) (x : Column → ℝ) :
    castMatrix ℝ (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x = targetOver m ↔ RealRawConstraints m x := by
  unfold RealRawConstraints
  constructor
  · intro hx
    have hl (i : Fin 3) : realLeftMass x i = 2 * m := by
      have h := congrFun hx (⟨i.val, by omega⟩ : Constraint)
      simpa only [Matrix.mulVec, dotProduct, castMatrix_apply, reducedMatrix, targetOver, dif_pos i.isLt,
        if_pos (show i.val < 5 by omega), realLeftMass, Fin.eta] using h
    have hr (j : Fin 2) : realRightMass x j.castSucc = 2 * m := by
      let r : Constraint := ⟨j.val + 3, by omega⟩
      have h := congrFun hx r
      have h3 : ¬r.val < 3 := by dsimp [r]; omega
      have h5 : r.val < 5 := by dsimp [r]; omega
      have hj : (⟨r.val - 3, by omega⟩ : Fin 3) = j.castSucc := by
        ext; dsimp [r]; omega
      simpa only [Matrix.mulVec, dotProduct, castMatrix_apply, reducedMatrix, targetOver, dif_neg h3,
        dif_pos h5, if_pos h5, hj, realRightMass] using h
    have he (e : Fin 17) : realReciprocalMass x e.castSucc = 0 := by
      let r : Constraint := ⟨e.val + 5, by omega⟩
      have h := congrFun hx r
      have h3 : ¬r.val < 3 := by dsimp [r]; omega
      have h5 : ¬r.val < 5 := by dsimp [r]; omega
      have h22 : r.val < 22 := by dsimp [r]; omega
      have he : (⟨r.val - 5, by omega⟩ : Fin 18) = e.castSucc := by
        ext; dsimp [r]; omega
      simpa only [Matrix.mulVec, dotProduct, castMatrix_apply, reducedMatrix, targetOver, dif_neg h3,
        dif_neg h5, dif_pos h22, if_neg h5, if_pos h22, he, realReciprocalMass] using h
    have hu : realUpperMass x = 15 * m := by
      have h := congrFun hx (22 : Constraint)
      simpa only [Matrix.mulVec, dotProduct, castMatrix_apply, reducedMatrix, targetOver, realUpperMass, dif_neg
        (show ¬(22 : Constraint).val < 3 by decide), dif_neg (show ¬(22 : Constraint).val < 5 by decide),
        dif_neg (show ¬(22 : Constraint).val < 22 by decide),
        if_neg (show ¬(22 : Constraint).val < 5 by decide),
        if_neg (show ¬(22 : Constraint).val < 22 by decide)] using h
    exact ⟨hl, Fin.lastCases (realRightMass_last hl hr) hr, Fin.lastCases (realReciprocalMass_last hl he hu) he⟩
  · rintro ⟨hl, hr, he⟩
    have hu : realUpperMass x = 15 * m := by
      have h := realUpperMass_relation x
      rw [← realLeftMass_sum x] at h
      simp only [he, hl, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
      norm_num at h
      linarith
    funext r
    simp only [Matrix.mulVec, dotProduct, castMatrix_apply, reducedMatrix, targetOver]
    by_cases h3 : r.val < 3
    · simpa only [dif_pos h3, if_pos (show r.val < 5 by omega), realLeftMass] using hl ⟨r.val, h3⟩
    by_cases h5 : r.val < 5
    · simpa only [dif_neg h3, dif_pos h5, if_pos h5, realRightMass] using hr ⟨r.val - 3, by omega⟩
    by_cases h22 : r.val < 22
    · simpa only [dif_neg h3, dif_neg h5, dif_pos h22, if_neg h5, if_pos h22, realReciprocalMass] using
        he ⟨r.val - 5, by omega⟩
    · simpa only [dif_neg h3, dif_neg h5, dif_neg h22, if_neg h5, if_neg h22, realUpperMass] using hu


/-- The normalized affine space of spectral densities has 301 free coordinates. -/
noncomputable def densityCoordinates :
    (Fin 301 → ℝ) ≃ {x : Column → ℝ // RealRawConstraints (1 / 6) x} where
  toFun f := ⟨completeOver (targetOver (1 / 6)) f,
    (real_reduced_iff_raw _ _).mp (completeOver_solves _ f)⟩
  invFun x := x.val ∘ freeColumn
  left_inv f := funext (completeOver_free _ f)
  right_inv x := Subtype.ext (completeOver_unique ((real_reduced_iff_raw _ _).mpr x.property))

theorem tangent_iff_original (x : Column → ℝ) :
    reducedLinear ℝ x = 0 ↔ RealRawConstraints 0 x := by
  rw [reducedLinear_apply, ← real_reduced_iff_raw]
  have h : targetOver (0 : ℝ) = 0 := by
    funext r
    simp [targetOver]
  rw [h]


/-- Scaling an integral free vector by (1/(6m)) scales its completion by
the same factor. This is the lattice-grid compatibility in Lemma 5.7. -/
theorem densityCoordinates_grid (m : ℕ) (hm : 0 < m) (f : Fin 301 → ℤ) (c : Column) :
    (densityCoordinates (fun i => (f i : ℝ) / (6 * m))).val c =
      (complete (target (m : ℤ)) f c : ℝ) / (6 * m) := by
  let scale : ℝ := (6 * (m : ℝ))⁻¹
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : scale • (fun r => (target (m : ℤ) r : ℝ)) = targetOver (1 / 6 : ℝ) := by
    funext r
    simp only [scale, Pi.smul_apply, smul_eq_mul, target, targetOver]
    split_ifs <;> push_cast <;> field_simp [hm'] <;> ring
  have hf : (fun i => (f i : ℝ) / (6 * m)) = scale • (fun i => (f i : ℝ)) := by
    funext i
    simp [scale, div_eq_mul_inv, mul_comm]
  change completeOver (targetOver (1 / 6 : ℝ)) _ c = _
  rw [← htarget, hf, completeOver_smul, Pi.smul_apply, completeOver_cast]
  simp [scale, div_eq_mul_inv, mul_comm]

end QEDE060.SpectralLattice
