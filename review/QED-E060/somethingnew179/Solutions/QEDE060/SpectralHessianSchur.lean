import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Solutions.QEDE060.SpectralLatticeLinear

/-!
# Schur complements for the spectral Hessian

Two bordered determinant identities reduce the determinant in the
301-dimensional free-coordinate chart to the small integral border.
-/

open Matrix

namespace QEDE060.SpectralHessianSchur

open SpectralLattice

section DoubleSchur

variable {ι κ ε R : Type*}

def stack (A : Matrix κ ι R) (E : Matrix ε ι R) : Matrix (κ ⊕ ε) ι R :=
  fun i j => Sum.elim (fun k => A k j) (fun e => E e j) i

@[simp] theorem stack_inl (A : Matrix κ ι R) (E : Matrix ε ι R) (i : κ) (j : ι) :
    stack A E (Sum.inl i) j = A i j := rfl

@[simp] theorem stack_inr (A : Matrix κ ι R) (E : Matrix ε ι R) (i : ε) (j : ι) :
    stack A E (Sum.inr i) j = E i j := rfl

variable [Fintype ι] [Fintype κ] [Fintype ε]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [CommRing R]

/-- Symmetric bordering by linear constraints. -/
def border (D : Matrix ι ι R) (A : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks D Aᵀ A 0

/-- Eliminating the first or the last invertible block of the same matrix
gives the two Schur complements used for the Hessian determinant. -/
theorem det_doubleSchur (D : Matrix ι ι R) (A : Matrix κ ι R)
    (E : Matrix ε ι R) (J : Matrix ε ε R) [Invertible D] [Invertible J] :
    J.det * (border (D - Eᵀ * ⅟J * E) A).det =
      D.det * (fromBlocks (0 : Matrix κ κ R) 0 0 J - stack A E * ⅟D * (stack A E)ᵀ).det := by
  let L : Matrix ε (ι ⊕ κ) R := (stack Eᵀ (0 : Matrix κ ε R))ᵀ
  let σ : ι ⊕ (κ ⊕ ε) ≃ (ι ⊕ κ) ⊕ ε := (Equiv.sumAssoc _ _ _).symm
  have hreindex :
      (fromBlocks (border D A) Lᵀ L J).submatrix σ σ =
        fromBlocks D (stack A E)ᵀ (stack A E) (fromBlocks 0 0 0 J) := by
    ext (i | i | i) (j | j | j) <;> rfl
  have h := det_submatrix_equiv_self σ (fromBlocks (border D A) Lᵀ L J)
  rw [hreindex, det_fromBlocks₁₁, det_fromBlocks₂₂] at h
  have hblock : border D A - Lᵀ * ⅟J * L = border (D - Eᵀ * ⅟J * E) A := by
    ext (i | i) (j | j) <;>
      simp [border, L, Matrix.mul_apply, Matrix.sub_apply]
  rw [hblock] at h
  exact h.symm

end DoubleSchur

private def constraintSwap : Equiv.Perm (Constraint ⊕ Constraint) :=
  Equiv.sumComm Constraint Constraint

private def swaps : List (Equiv.Perm (Constraint ⊕ Constraint)) :=
  (List.finRange 23).map fun i => Equiv.swap (Sum.inl i) (Sum.inr i)

private theorem swaps_prod : swaps.prod = constraintSwap := by
  ext i
  revert i
  decide +kernel

private theorem constraintSwap_sign : Equiv.Perm.sign constraintSwap = -1 := by
  rw [← swaps_prod, map_list_prod]
  simp [swaps, List.map_map, Function.comp_def]

section IdentityBorder

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The saddle block created by the normalized constraint rows. -/
private def saddle (G : Matrix Constraint Constraint R) :
    Matrix (Constraint ⊕ Constraint) (Constraint ⊕ Constraint) R :=
  fromBlocks G 1 1 0

private theorem saddle_det (G : Matrix Constraint Constraint R) : (saddle G).det = -1 := by
  have h : (saddle G).submatrix id constraintSwap = fromBlocks 1 G 0 1 := by
    ext (i | i) (j | j) <;> rfl
  have h' := det_permute' constraintSwap (saddle G)
  rw [h, det_fromBlocks_zero₂₁, det_one, one_mul, constraintSwap_sign] at h'
  push_cast at h'
  simpa using (congrArg Neg.neg h').symm

private def saddleInv (G : Matrix Constraint Constraint R) :
    Matrix (Constraint ⊕ Constraint) (Constraint ⊕ Constraint) R :=
  fromBlocks 0 1 1 (-G)

private theorem saddleLeft (G : Matrix Constraint Constraint R) :
    saddleInv G * saddle G = 1 := by
  simp [saddleInv, saddle, fromBlocks_multiply]

private theorem saddleRight (G : Matrix Constraint Constraint R) :
    saddle G * saddleInv G = 1 := by
  simp [saddleInv, saddle, fromBlocks_multiply]

/-- With identity pivot columns, the bordered determinant is minus the
determinant of the free-coordinate block. -/
theorem det_identityBorder (G : Matrix Constraint Constraint R) (U : Matrix Constraint ι R)
    (V : Matrix ι Constraint R) (H : Matrix ι ι R) :
    (border (fromBlocks G U V H) ((stack (1 : Matrix Constraint Constraint R) (0 : Matrix ι Constraint R))ᵀ)).det =
      -H.det := by
  let σ : (Constraint ⊕ Constraint) ⊕ ι ≃ (Constraint ⊕ ι) ⊕ Constraint :=
    (Equiv.sumAssoc _ _ _).trans
      ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)) |>.trans (Equiv.sumAssoc _ _ _).symm
  let A : Matrix Constraint (Constraint ⊕ ι) R :=
    (stack (1 : Matrix Constraint Constraint R) (0 : Matrix ι Constraint R))ᵀ
  let B : Matrix (Constraint ⊕ Constraint) ι R := stack U (0 : Matrix Constraint ι R)
  let C : Matrix ι (Constraint ⊕ Constraint) R := (stack Vᵀ (0 : Matrix Constraint ι R))ᵀ
  have hreindex :
      (border (fromBlocks G U V H) A).submatrix σ σ = fromBlocks (saddle G) B C H := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [border, A, B, C, σ, saddle, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  let : Invertible (saddle G) :=
    ⟨saddleInv G, saddleLeft G, saddleRight G⟩
  have hc : C * saddleInv G * B = 0 := by
    ext i j
    simp [C, B, saddleInv, Matrix.mul_apply, Fintype.sum_sum_type]
  have h := (det_submatrix_equiv_self σ (border (fromBlocks G U V H) A)).symm
  rw [hreindex, det_fromBlocks₁₁, saddle_det] at h
  change _ = _ * (H - C * saddleInv G * B).det at h
  simpa only [hc, sub_zero, neg_one_mul] using h

end IdentityBorder

end QEDE060.SpectralHessianSchur
