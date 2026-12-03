import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Solutions.QEDE060.CycleParameters

/-!
# Colour transitions along an oriented cycle

The six states in Section 3 of Díaz et al. are ordered pairs of different
colours. The exact matrix trace gives the cycle correction in (3.1).
-/

namespace OpenProblems.QEDE060.CycleTransition

/-- The two successive colours recorded by a transition state. -/
def colourPair : Fin 6 → Fin 3 × Fin 3 :=
  ![(0,1), (1,0), (2,0), (0,2), (1,2), (2,1)]

noncomputable def transition : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 7/30, 0, 0, 8/30, 0;
     7/30, 0, 0, 8/30, 0, 0;
     8/30, 0, 0, 7/30, 0, 0;
     0, 0, 7/30, 0, 0, 8/30;
     0, 0, 8/30, 0, 0, 7/30;
     0, 8/30, 0, 0, 7/30, 0]

theorem transition_apply (i j : Fin 6) : transition i j =
    if (colourPair i).2 = (colourPair j).1 then
      if (colourPair i).1 = (colourPair j).2 then 7/30 else 8/30
    else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [transition, colourPair, Fin.ext_iff]

private noncomputable def basis : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, -1, -5, 7, -3, 7;
     1, 1, -7, -3, -7, -5;
     1, -1, -3, -7, -5, -7;
     1, 1, 7, -5, 7, -3;
     1, -1, 8, 0, 8, 0;
     1, 1, 0, 8, 0, 8]

private noncomputable def inverse : Matrix (Fin 6) (Fin 6) ℝ :=
  (1/48 : ℝ) •
    !![8, 8, 8, 8, 8, 8;
       -8, 8, -8, 8, -8, 8;
       -13, -7, 11, -7, 2, 14;
       -7, 11, -7, -13, 14, 2;
       11, 7, -13, 7, 2, -14;
       7, -13, 7, 11, -14, 2]

private noncomputable def eigenvalues : Fin 6 → ℝ :=
  ![1/2, 1/30, -1/10, -1/10, -1/6, -1/6]

private theorem matrix_mul_basis :
    transition * basis = basis * Matrix.diagonal eigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num
    [transition, basis, eigenvalues, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

private theorem basis_mul_inverse : basis * inverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num
    [basis, inverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem inverse_mul_basis : inverse * basis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num
    [basis, inverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem pow_mul_basis (k : ℕ) : transition ^ k * basis =
    basis * (Matrix.diagonal eigenvalues) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = transition * (transition ^ k * basis) := by rw [pow_succ', mul_assoc]
      _ = (transition * basis) * (Matrix.diagonal eigenvalues)^k := by rw [ih, mul_assoc]
      _ = _ := by rw [matrix_mul_basis, pow_succ', mul_assoc]

theorem trace_transition_pow (k : ℕ) :
    Matrix.trace (transition ^ k) = (1/2 : ℝ)^k * (1 + cycleShift k) := by
  have h := congrArg (fun M => M * inverse) (pow_mul_basis k)
  change transition ^ k * basis * inverse = basis * (Matrix.diagonal eigenvalues) ^ k * inverse at h
  rw [mul_assoc, basis_mul_inverse, mul_one] at h
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, inverse_mul_basis, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  simp only [eigenvalues, Pi.pow_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, cycleShift]
  rw [show (1/30 : ℝ) = (1/2) * (1/15) by norm_num,
    show (-1/10 : ℝ) = (1/2) * (-1/5) by norm_num,
    show (-1/6 : ℝ) = (1/2) * (-1/3) by norm_num]
  simp only [mul_pow]
  ring

end OpenProblems.QEDE060.CycleTransition
