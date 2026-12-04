import Mathlib.LinearAlgebra.Matrix.Block
import Solutions.QEDE060.SpectralHessianData
import Solutions.QEDE060.SpectralLattice

/-!
# Determinant of the spectral Hessian border

The determinant of the integral 41 by 41 border is checked by a triangular
factorization over the integers. This avoids evaluating a determinant by
permutation expansion.
-/

open Matrix

namespace QEDE060.SpectralHessianBorder

open SpectralHessianData

abbrev BorderIndex := Fin 41

def numericBorder : Matrix BorderIndex BorderIndex ℤ := fun i j =>
  (borderEntries.getD i.val #[]).getD j.val 0

private def lower : Matrix BorderIndex BorderIndex ℤ := fun i j =>
  (lowerEntries.getD i.val #[]).getD j.val 0

private def factorWeight (i : BorderIndex) : ℤ :=
  factorMultipliers.getD i.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem factorEntries : ∀ i j : BorderIndex,
    (∑ k : BorderIndex, lower i k * factorWeight k * lower j k) =
      factorScale * numericBorder i j := by
  decide +kernel

private theorem factorization :
    factorScale • (numericBorder : Matrix BorderIndex BorderIndex ℤ) =
      lower * Matrix.diagonal factorWeight * (lower : Matrix BorderIndex BorderIndex ℤ)ᵀ := by
  funext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simpa only [Matrix.mul_diagonal, Matrix.transpose_apply] using (factorEntries i j).symm

private theorem lower_zero : ∀ i j : BorderIndex,
    (if i.val < j.val then lower i j else 0) = 0 := by
  decide +kernel

private theorem lower_triangular : (lower : Matrix BorderIndex BorderIndex ℤ).IsLowerTriangular :=
  fun i j h => by
    have hij : i.val < j.val := h
    simpa only [if_pos hij] using lower_zero i j

def determinantValue : ℤ :=
  -(2^5 * 3^54 * 5^86 * 7^12 * 11^14 * 13 * 17 * 79^4)

set_option maxRecDepth 10000 in
private theorem factor_det_value :
    factorScale ^ 41 * determinantValue =
      (∏ i : BorderIndex, lower i i) * (∏ i : BorderIndex, factorWeight i) *
        ∏ i : BorderIndex, lower i i := by
  decide +kernel

theorem numericBorder_det : (numericBorder : Matrix BorderIndex BorderIndex ℤ).det = determinantValue := by
  have h := congrArg Matrix.det factorization
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_of_isLowerTriangular _ lower_triangular] at h
  change factorScale ^ 41 * _ = _ at h
  apply mul_left_cancel₀ (pow_ne_zero 41 (show factorScale ≠ 0 by decide +kernel))
  exact h.trans factor_det_value.symm

end QEDE060.SpectralHessianBorder
