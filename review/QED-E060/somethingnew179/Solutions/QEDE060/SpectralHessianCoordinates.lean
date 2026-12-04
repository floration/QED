import Solutions.QEDE060.SpectralHessianSchur

/-!
# Determinant in the free spectral coordinates

The change of basis is unimodular by the certified inverse of the pivot
matrix. Consequently the lattice-compatible Hessian determinant is the
negative of the determinant of its bordered ambient matrix.
-/

open Matrix

namespace QEDE060.SpectralHessianSchur

open SpectralLattice

abbrev ChartIndex := Constraint ⊕ Fin 301

variable {R : Type*} [CommRing R]

private def columnChange (R : Type*) [CommRing R] : Matrix ChartIndex ChartIndex R :=
  fromBlocks (castMatrix R pivotInverse) (-(castMatrix R pivotInverse * castMatrix R freeMatrix)) 0 1

private theorem int_pivotInverse_det_unit : IsUnit pivotInverse.det := by
  refine ⟨⟨pivotInverse.det, pivotMatrix.det, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.det_mul, pivot_left_inverse, Matrix.det_one]
  · rw [← Matrix.det_mul, pivot_right_inverse, Matrix.det_one]

private theorem columnChange_det_sq : ((columnChange R).det : R) ^ 2 = 1 := by
  rw [columnChange, det_fromBlocks_zero₂₁, det_one, mul_one]
  have hc : (castMatrix R pivotInverse).det = (pivotInverse.det : R) :=
    ((Int.castRingHom R).map_det pivotInverse).symm
  rw [hc]
  rcases Int.isUnit_iff.mp int_pivotInverse_det_unit with h | h <;> simp [h]

private noncomputable def chartConstraint (R : Type*) [CommRing R] : Matrix Constraint ChartIndex R :=
  (castMatrix R reducedMatrix).submatrix id columnOrderEquiv

private theorem chartConstraint_blocks :
    chartConstraint R =
      (stack (castMatrix R pivotMatrix)ᵀ (castMatrix R freeMatrix)ᵀ)ᵀ := by
  ext i (j | j) <;> simp [chartConstraint, pivotMatrix, freeMatrix]

private def identityConstraint (R : Type*) [CommRing R] : Matrix Constraint ChartIndex R :=
  (stack (1 : Matrix Constraint Constraint R) (0 : Matrix (Fin 301) Constraint R))ᵀ

private theorem chartConstraint_normalized :
    chartConstraint R * columnChange R = identityConstraint R := by
  rw [chartConstraint_blocks]
  ext i (j | j)
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [transpose_apply, stack_inl, stack_inr, columnChange, fromBlocks_apply₁₁,
      fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, identityConstraint]
    have h := congrFun (congrFun (cast_pivot_right_inverse (R := R)) i) j
    rw [Matrix.mul_apply] at h
    simpa [Matrix.one_apply, eq_comm] using h
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [transpose_apply, stack_inl, stack_inr, columnChange, fromBlocks_apply₁₂,
      fromBlocks_apply₂₂, Matrix.neg_apply, mul_neg, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true,
      identityConstraint, Matrix.zero_apply]
    have h : castMatrix R pivotMatrix * (castMatrix R pivotInverse * castMatrix R freeMatrix) =
        castMatrix R freeMatrix := by
      rw [← Matrix.mul_assoc, cast_pivot_right_inverse, Matrix.one_mul]
    rw [Finset.sum_neg_distrib, ← Matrix.mul_apply, h, neg_add_cancel]

private theorem columnChange_right :
    (columnChange R).submatrix id Sum.inr =
      (castMatrix R tangentMatrix).submatrix columnOrderEquiv id := by
  ext (i | i) j
  · rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, columnChange, fromBlocks_apply₁₂]
    simp only [castMatrix_apply, tangentMatrix, Equiv.symm_apply_apply, tangentEntry, Int.cast_neg]
    rw [show (castMatrix R pivotInverse * castMatrix R freeMatrix) =
        castMatrix R (pivotInverse * freeMatrix) from
      (Matrix.map_mul (f := Int.castRingHom R)).symm]
    rfl
  · change columnChange R (Sum.inr i) (Sum.inr j) =
      (tangentEntry (columnOrderEquiv.symm (columnOrderEquiv (Sum.inr i))) j : R)
    rw [Equiv.symm_apply_apply]
    simp [columnChange, tangentEntry, Matrix.one_apply]

private theorem chart_hessian_free (H : Matrix Column Column R) :
    ((columnChange R)ᵀ * H.submatrix columnOrderEquiv columnOrderEquiv * columnChange R).toBlocks₂₂ =
      (castMatrix R tangentMatrix)ᵀ * H * castMatrix R tangentMatrix := by
  change ((columnChange R)ᵀ * H.submatrix columnOrderEquiv columnOrderEquiv *
    columnChange R).submatrix Sum.inr Sum.inr = _
  rw [Matrix.submatrix_mul _ _ Sum.inr id Sum.inr Function.bijective_id]
  rw [Matrix.submatrix_mul _ _ Sum.inr id id Function.bijective_id]
  rw [← Matrix.transpose_submatrix, columnChange_right]
  have hH : (H.submatrix columnOrderEquiv columnOrderEquiv).submatrix id id =
      H.submatrix columnOrderEquiv columnOrderEquiv := rfl
  rw [hH, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- Bordered ambient determinant and lattice-compatible free coordinate
determinant, over any commutative coefficient ring. -/
theorem spectral_bordered_det (H : Matrix Column Column R) :
    (border H (castMatrix R reducedMatrix)).det =
      -((castMatrix R tangentMatrix)ᵀ * H * castMatrix R tangentMatrix).det := by
  let Hr : Matrix ChartIndex ChartIndex R := H.submatrix columnOrderEquiv columnOrderEquiv
  let Ar : Matrix Constraint ChartIndex R := chartConstraint R
  let T := columnChange R
  let S : Matrix (ChartIndex ⊕ Constraint) (ChartIndex ⊕ Constraint) R := fromBlocks T 0 0 1
  let Ht := Tᵀ * Hr * T
  have hs : S.det ^ 2 = 1 := by
    simpa [S, T, det_fromBlocks_zero₂₁] using (columnChange_det_sq (R := R))
  have hr :
      (border H (castMatrix R reducedMatrix)).submatrix
        (columnOrderEquiv.sumCongr (Equiv.refl Constraint))
        (columnOrderEquiv.sumCongr (Equiv.refl Constraint)) = border Hr Ar := by
    ext (i | i) (j | j) <;> rfl
  have hdet := det_submatrix_equiv_self (columnOrderEquiv.sumCongr (Equiv.refl Constraint))
    (border H (castMatrix R reducedMatrix))
  rw [hr] at hdet
  have he : Sᵀ * border Hr Ar * S = border Ht (identityConstraint R) := by
    have hc : Ar * T = identityConstraint R := chartConstraint_normalized
    simp [S, Ht, border, fromBlocks_transpose, fromBlocks_multiply, hc, ← Matrix.transpose_mul]
  have hcongr := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hcongr
  have hdet' : (border Ht (identityConstraint R)).det = (border Hr Ar).det := by
    calc
      _ = S.det * (border Hr Ar).det * S.det := hcongr.symm
      _ = S.det ^ 2 * (border Hr Ar).det := by ring
      _ = _ := by rw [hs, one_mul]
  rw [← hdet, ← hdet', identityConstraint, ← fromBlocks_toBlocks Ht, det_identityBorder]
  exact congrArg (fun M : Matrix (Fin 301) (Fin 301) R => -M.det) (chart_hessian_free H)

end QEDE060.SpectralHessianSchur
