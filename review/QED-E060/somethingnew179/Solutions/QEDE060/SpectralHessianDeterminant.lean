import Mathlib.Tactic.FieldSimp
import Solutions.QEDE060.SpectralHessianCoordinates
import Solutions.QEDE060.SpectralHessianGram

/-!
# Exact determinant of the restricted spectral Hessian

The ambient negative Hessian is diagonal minus the contribution of the
eighteen reciprocal matching masses. The integer border is its small
Schur complement at the uniform spectral density.
-/

open Matrix

namespace QEDE060.SpectralHessianDeterminant

open SpectralLattice SpectralHessianBorder SpectralHessianSchur

private def A : Matrix Constraint Column ℚ := castMatrix ℚ reducedMatrix
private def E : Matrix (Fin 18) Column ℚ := castMatrix ℚ lowerEndpointMatrix
private noncomputable def T : Matrix Column (Fin 301) ℚ := castMatrix ℚ tangentMatrix

private def weight (c : Column) : ℚ := (spectrumWeight c : ℚ)
private def localWeight (s : Fin 36) : ℚ := weight (labelEquiv (0, s))

private theorem weight_local (v : Fin 9) (s : Fin 36) :
    weight (labelEquiv (v, s)) = localWeight s := by
  simp [weight, localWeight, spectrumWeight, spectrum]

private theorem localWeight_nonzero : ∀ s : Fin 36, localWeight s ≠ 0 := by
  decide +kernel

private theorem weight_nonzero (c : Column) : weight c ≠ 0 := by
  obtain ⟨⟨v,s⟩, rfl⟩ := labelEquiv.surjective c
  rw [weight_local]
  exact localWeight_nonzero s

/-- Diagonal contribution of the entropy term at the uniform density. -/
def entropyDiagonal : Matrix Column Column ℚ :=
  diagonal fun c => 8100 / weight c

private def entropyInverse : Matrix Column Column ℚ :=
  diagonal fun c => weight c / 8100

private theorem entropyDiagonal_mul_inv :
    entropyDiagonal * entropyInverse = 1 := by
  rw [entropyDiagonal, entropyInverse, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext c
  field_simp [weight_nonzero c]

private theorem entropyInverse_mul_diagonal :
    entropyInverse * entropyDiagonal = 1 := by
  rw [entropyDiagonal, entropyInverse, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext c
  field_simp [weight_nonzero c]

private def J : Matrix (Fin 18) (Fin 18) ℚ := (5 / 36 : ℚ) • 1
private def Jinv : Matrix (Fin 18) (Fin 18) ℚ := (36 / 5 : ℚ) • 1

private theorem J_mul_inv : J * Jinv = 1 := by
  rw [J, Jinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

private theorem Jinv_mul_J : Jinv * J = 1 := by
  rw [J, Jinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

/-- Ambient negative Hessian on reciprocal directions, with each matching
mass contributing twice through its two equal orientations. -/
def negativeHessian : Matrix Column Column ℚ :=
  entropyDiagonal - (36 / 5 : ℚ) • (Eᵀ * E)

private theorem negativeHessian_eq :
    negativeHessian = entropyDiagonal - Eᵀ * Jinv * E := by
  simp [negativeHessian, Jinv, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def restrictedHessian : Matrix (Fin 301) (Fin 301) ℚ :=
  -(Tᵀ * negativeHessian * T)


theorem negativeHessian_components :
    negativeHessian = diagonal (fun c => (8100 : ℚ) / (spectrumWeight c : ℚ)) -
      (36 / 5 : ℚ) •
        ((castMatrix ℚ lowerEndpointMatrix)ᵀ * castMatrix ℚ lowerEndpointMatrix) := rfl

theorem neg_restrictedHessian :
    -restrictedHessian =
      (castMatrix ℚ tangentMatrix)ᵀ * negativeHessian * castMatrix ℚ tangentMatrix := by
  simp [restrictedHessian, T]

private def κ : Constraint ⊕ Fin 18 ≃ BorderIndex := finSumFinEquiv

private theorem stack_eq_borderRow (r : Constraint ⊕ Fin 18) (c : Column) :
    stack A E r c = (borderRow (κ r) c : ℚ) := by
  cases r with
  | inl i =>
    change (reducedMatrix i c : ℚ) = (borderRow (Fin.castAdd 18 i) c : ℚ)
    simp [borderRow, i.isLt, Fin.eta]
  | inr e =>
    change (lowerEndpointCoefficient e c : ℚ) = (borderRow (Fin.natAdd 23 e) c : ℚ)
    simp [borderRow, Fin.eta]

private theorem borderDiagonal_blocks :
    (castMatrix ℚ (diagonal borderDiagonal)).submatrix κ κ =
      fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0
        ((1125 : ℚ) • (1 : Matrix (Fin 18) (Fin 18) ℚ)) := by
  ext (i | i) (j | j)
  · have hi : ¬23 ≤ (κ (Sum.inl i)).val := by exact Nat.not_le.mpr i.isLt
    simp [Matrix.diagonal_apply, κ.injective.eq_iff, borderDiagonal, hi]
  · simp [κ.injective.eq_iff]
  · simp [κ.injective.eq_iff]
  · have hi : 23 ≤ (κ (Sum.inr i)).val := by change 23 ≤ 23 + i.val; omega
    simp [Matrix.diagonal_apply, κ.injective.eq_iff, borderDiagonal, hi, Matrix.one_apply,
      smul_eq_mul, mul_ite]

private theorem border_cast_eq :
    (castMatrix ℚ gramBorder).submatrix κ κ =
      fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0
        ((1125 : ℚ) • (1 : Matrix (Fin 18) (Fin 18) ℚ)) -
        stack A E * diagonal weight * (stack A E)ᵀ := by
  have hd r q := congrFun (congrFun borderDiagonal_blocks r) q
  ext r q
  rw [Matrix.sub_apply, ← hd r q, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, castMatrix_apply, gramBorder, Int.cast_sub, Int.cast_sum,
    Matrix.mul_diagonal, transpose_apply, stack_eq_borderRow, Int.cast_mul, weight]

private theorem schur_eq_small_border :
    fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0 J -
        stack A E * entropyInverse * (stack A E)ᵀ =
      (1 / 8100 : ℚ) • (castMatrix ℚ gramBorder).submatrix κ κ := by
  have hd : (1 / 8100 : ℚ) • diagonal weight = entropyInverse := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, entropyInverse]
    split_ifs <;> ring
  have hj : (1 / 8100 : ℚ) • fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0
      ((1125 : ℚ) • (1 : Matrix (Fin 18) (Fin 18) ℚ)) =
      fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0 J := by
    ext (i | i) (j | j) <;> norm_num [J, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite]
  rw [border_cast_eq, smul_sub, hj, ← Matrix.smul_mul, ← Matrix.mul_smul, hd]

private theorem det_J : J.det = (5 / 36 : ℚ) ^ 18 := by
  rw [J, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

private theorem det_localWeight :
    (∏ s : Fin 36, (8100 : ℚ) / localWeight s) = 2^24 * 3^128 * 5^36 := by
  decide +kernel

theorem det_entropyDiagonal : entropyDiagonal.det = (2 : ℚ)^216 * 3^1152 * 5^324 := by
  rw [entropyDiagonal, Matrix.det_diagonal, ← labelEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [weight_local, det_localWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

private theorem det_small_border :
    ((1 / 8100 : ℚ) • (castMatrix ℚ gramBorder).submatrix κ κ).det =
      (1 / 8100 : ℚ)^41 * (determinantValue : ℚ) := by
  rw [Matrix.det_smul, Matrix.det_submatrix_equiv_self, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  have h : (castMatrix ℚ gramBorder).det = (gramBorder.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det gramBorder).symm
  rw [h, gramBorder_det]

/-- The factorized determinant in Lemma 5.8, checked using the integer
pivot and border certificates and the two Schur complements. -/
theorem restrictedHessian_det :
    restrictedHessian.det = -((2 : ℚ)^175 * 3^1078 * 5^310 * 7^12 * 11^14 * 13 * 17 * 79^4) := by
  let : Invertible entropyDiagonal :=
    ⟨entropyInverse, entropyInverse_mul_diagonal, entropyDiagonal_mul_inv⟩
  let : Invertible J := ⟨Jinv, Jinv_mul_J, J_mul_inv⟩
  have h := det_doubleSchur entropyDiagonal A E J
  change J.det * (border (entropyDiagonal - Eᵀ * Jinv * E) A).det =
    entropyDiagonal.det *
      (fromBlocks (0 : Matrix Constraint Constraint ℚ) 0 0 J -
        stack A E * entropyInverse * (stack A E)ᵀ).det at h
  rw [← negativeHessian_eq, show A = castMatrix ℚ reducedMatrix from rfl, spectral_bordered_det,
    show castMatrix ℚ reducedMatrix = A from rfl, schur_eq_small_border, det_small_border,
    det_entropyDiagonal, det_J] at h
  have hneg : restrictedHessian.det =
      -((castMatrix ℚ tangentMatrix)ᵀ * negativeHessian * castMatrix ℚ tangentMatrix).det := by
    rw [restrictedHessian, Matrix.det_neg, Fintype.card_fin]
    norm_num [T]
  rw [← hneg] at h
  apply mul_left_cancel₀ (show (5 / 36 : ℚ)^18 ≠ 0 by norm_num)
  refine h.trans ?_
  unfold determinantValue
  decide +kernel

end QEDE060.SpectralHessianDeterminant
