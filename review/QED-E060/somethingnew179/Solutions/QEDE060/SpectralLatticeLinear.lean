import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Solutions.QEDE060.SpectralLattice

/-!
# Scalar extension of the spectral lattice

The integer pivot inverse works over every coefficient ring. In particular,
the homogeneous real constraint space has a basis specified by the same
free coordinates as the integer lattice.
-/

open Matrix Module

set_option maxRecDepth 3500

namespace QEDE060.SpectralLattice

section ScalarExtension

variable {R : Type*} [CommRing R]

def castMatrix (R : Type*) [CommRing R] {a b : Type*} (A : Matrix a b ℤ) : Matrix a b R :=
  A.map (Int.castRingHom R)

@[simp] theorem castMatrix_apply {a b : Type*} (A : Matrix a b ℤ) (i : a) (j : b) :
    castMatrix R A i j = (A i j : R) := rfl

theorem cast_pivot_right_inverse :
    castMatrix R pivotMatrix * castMatrix R pivotInverse = 1 := by
  unfold castMatrix
  rw [← Matrix.map_mul (f := Int.castRingHom R), pivot_right_inverse]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem cast_pivot_left_inverse :
    castMatrix R pivotInverse * castMatrix R pivotMatrix = 1 := by
  unfold castMatrix
  rw [← Matrix.map_mul (f := Int.castRingHom R), pivot_left_inverse]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem cast_reduced_mulVec (x : Column → R) :
    castMatrix R (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x =
      castMatrix R pivotMatrix *ᵥ (x ∘ pivotColumn) + castMatrix R freeMatrix *ᵥ (x ∘ freeColumn) := by
  funext r
  change (∑ c, (reducedMatrix r c : R) * x c) =
    (∑ i, (pivotMatrix r i : R) * x (pivotColumn i)) + ∑ j, (freeMatrix r j : R) * x (freeColumn j)
  rw [← columnOrderEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

noncomputable def completeOver (b : Constraint → R) (f : Fin 301 → R) : Column → R :=
  Sum.elim (castMatrix R pivotInverse *ᵥ (b - castMatrix R freeMatrix *ᵥ f)) f ∘ columnOrderEquiv.symm

@[simp] theorem completeOver_pivot (b : Constraint → R) (f : Fin 301 → R) (i : Constraint) :
    completeOver b f (pivotColumn i) =
      (castMatrix R pivotInverse *ᵥ (b - castMatrix R freeMatrix *ᵥ f)) i := by
  rw [← columnOrderEquiv_inl]
  simp only [completeOver, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem completeOver_free (b : Constraint → R) (f : Fin 301 → R) (i : Fin 301) :
    completeOver b f (freeColumn i) = f i := by
  rw [← columnOrderEquiv_inr]
  simp only [completeOver, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem completeOver_solves (b : Constraint → R) (f : Fin 301 → R) :
    castMatrix R (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ completeOver b f = b := by
  have hp := funext (completeOver_pivot b f)
  have hf := funext (completeOver_free b f)
  rw [cast_reduced_mulVec]
  change castMatrix R pivotMatrix *ᵥ (fun i => completeOver b f (pivotColumn i)) +
    castMatrix R freeMatrix *ᵥ (fun j => completeOver b f (freeColumn j)) = b
  rw [hp, hf, Matrix.mulVec_mulVec, cast_pivot_right_inverse, Matrix.one_mulVec]
  exact sub_add_cancel _ _

theorem completeOver_unique {x : Column → R} {b : Constraint → R}
    (hx : castMatrix R (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x = b) :
    completeOver b (x ∘ freeColumn) = x := by
  rw [cast_reduced_mulVec] at hx
  have hp : castMatrix R pivotMatrix *ᵥ (x ∘ pivotColumn) = b - castMatrix R freeMatrix *ᵥ (x ∘ freeColumn) :=
    eq_sub_of_add_eq hx
  have hp' := congrArg (castMatrix R pivotInverse).mulVec hp
  rw [Matrix.mulVec_mulVec, cast_pivot_left_inverse, Matrix.one_mulVec] at hp'
  funext c
  obtain ⟨a, rfl⟩ := columnOrderEquiv.surjective c
  cases a with
  | inl i =>
    rw [columnOrderEquiv_inl, completeOver_pivot, ← hp']
    rfl
  | inr j => simp

/-- Scalar extension of the balanced right-hand side. At `m = 1/6` this is
the system of spectral densities appearing in Lemma 5.7. -/
def targetOver (m : R) (r : Constraint) : R :=
  if r.val < 5 then 2 * m else if r.val < 22 then 0 else 15 * m

/-- The linear map imposing the reduced spectral constraints. -/
def reducedLinear (R : Type*) [CommRing R] : (Column → R) →ₗ[R] Constraint → R :=
  Matrix.toLin' (castMatrix R (reducedMatrix : Matrix Constraint Column ℤ))

@[simp] theorem reducedLinear_apply (x : Column → R) :
    reducedLinear R x = castMatrix R (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x := rfl

abbrev TangentSpace (R : Type*) [CommRing R] :=
  (reducedLinear R).ker

/-- An explicit integer matrix for the free-coordinate embedding, retained
over the integers for exact Hessian calculations. -/
def tangentEntry (a : Constraint ⊕ Fin 301) (j : Fin 301) : ℤ :=
  match a with
  | Sum.inl i => -(pivotInverse * freeMatrix) i j
  | Sum.inr k => if k = j then 1 else 0

noncomputable def tangentMatrix : Matrix Column (Fin 301) ℤ :=
  fun c j => tangentEntry (columnOrderEquiv.symm c) j

theorem tangentMatrix_apply (f : Fin 301 → R) :
    castMatrix R tangentMatrix *ᵥ f = completeOver 0 f := by
  have hfree (j : Fin 301) :
      castMatrix R tangentMatrix (freeColumn j) = (1 : Matrix (Fin 301) (Fin 301) R) j := by
    funext k
    rw [← columnOrderEquiv_inr]
    simp only [castMatrix, Matrix.map_apply, tangentMatrix,
      Equiv.symm_apply_apply, tangentEntry, Matrix.one_apply]
    split_ifs <;> simp
  have hpivot (i : Constraint) :
      castMatrix R tangentMatrix (pivotColumn i) =
        -(castMatrix R pivotInverse * castMatrix R freeMatrix) i := by
    funext k
    rw [← columnOrderEquiv_inl]
    simp only [castMatrix, Matrix.map_apply, tangentMatrix,
      Equiv.symm_apply_apply, tangentEntry, Pi.neg_apply, map_neg, ← Matrix.map_mul]
  funext c
  obtain ⟨a, rfl⟩ := columnOrderEquiv.surjective c
  cases a with
  | inl i =>
    rw [columnOrderEquiv_inl, completeOver_pivot, zero_sub, mulVec_neg, mulVec_mulVec]
    change (castMatrix R tangentMatrix (pivotColumn i)) ⬝ᵥ f = _
    rw [hpivot, neg_dotProduct]
    rfl
  | inr j =>
    rw [columnOrderEquiv_inr, completeOver_free]
    change (castMatrix R tangentMatrix (freeColumn j)) ⬝ᵥ f = _
    rw [hfree]
    exact congrFun (one_mulVec f) j

/-- The tangent space has the free-coordinate basis of the integral lattice. -/
noncomputable def freeLinearEquiv (R : Type*) [CommRing R] : (Fin 301 → R) ≃ₗ[R] TangentSpace R where
  toFun f := ⟨castMatrix R tangentMatrix *ᵥ f, by
    rw [LinearMap.mem_ker, reducedLinear_apply, tangentMatrix_apply, completeOver_solves]⟩
  invFun x := x.val ∘ freeColumn
  left_inv f := by
    funext j
    change (castMatrix R tangentMatrix *ᵥ f) (freeColumn j) = f j
    rw [tangentMatrix_apply]
    exact completeOver_free 0 f j
  right_inv x := Subtype.ext (by
    change castMatrix R tangentMatrix *ᵥ (x.val ∘ freeColumn) = x.val
    rw [tangentMatrix_apply]
    exact completeOver_unique (LinearMap.mem_ker.mp x.property))
  map_add' f g := Subtype.ext (Matrix.mulVec_add _ f g)
  map_smul' c f := Subtype.ext (Matrix.mulVec_smul _ c f)

noncomputable def tangentBasis (R : Type*) [CommRing R] : Basis (Fin 301) R (TangentSpace R) :=
  (Pi.basisFun R (Fin 301)).map (freeLinearEquiv R)


/-- Any target in the scalar-extended constraints can be reached. -/
theorem reducedLinear_surjective : Function.Surjective (reducedLinear R) :=
  fun b => ⟨completeOver b 0, completeOver_solves b 0⟩

theorem completeOver_cast (b : Constraint → ℤ) (f : Fin 301 → ℤ) (c : Column) :
    (complete b f c : R) =
      completeOver (fun i => (b i : R)) (fun j => (f j : R)) c := by
  obtain ⟨a, rfl⟩ := columnOrderEquiv.surjective c
  cases a with
  | inl i =>
    simp only [columnOrderEquiv_inl, complete_pivot, completeOver_pivot]
    change Int.castRingHom R ((pivotInverse *ᵥ (b - freeMatrix *ᵥ f)) i) = _
    rw [RingHom.map_mulVec]
    have hv : Int.castRingHom R ∘ (b - freeMatrix *ᵥ f) =
        (fun j => (b j : R)) - castMatrix R freeMatrix *ᵥ (fun k => (f k : R)) := by
      funext j
      change Int.castRingHom R (b j - (freeMatrix *ᵥ f) j) = _
      rw [map_sub, RingHom.map_mulVec]
      rfl
    rw [hv]
    rfl
  | inr j => simp


theorem completeOver_smul (t : R) (b : Constraint → R) (f : Fin 301 → R) :
    completeOver (t • b) (t • f) = t • completeOver b f := by
  funext c
  obtain ⟨a, rfl⟩ := columnOrderEquiv.surjective c
  cases a with
  | inl i =>
    simp only [columnOrderEquiv_inl, completeOver_pivot, Pi.smul_apply,
      Matrix.mulVec_smul, ← smul_sub]
  | inr j => simp

end ScalarExtension

theorem real_tangent_finrank : Module.finrank ℝ (TangentSpace ℝ) = 301 := by
  simpa using Module.finrank_eq_card_basis (tangentBasis ℝ)

end QEDE060.SpectralLattice
