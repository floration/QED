import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Solutions.QEDE060.UniformHessian

/-!
# Integral coordinates for the spectral lattice

The eighteen signed reciprocity rows have a parity dependence with the
colour margins. Replace the final reciprocity row by the total mass at the
upper endpoints. For a histogram of size `6 * m` with reciprocal edges,
this mass is `15 * m`. The resulting integer matrix has a unit pivot minor.
-/

open scoped BigOperators

namespace QEDE060.SpectralLattice

open Matrix UniformHessian

abbrev Column := Fin 324
abbrev Constraint := Fin 23

private theorem spectra_length : SpectrumData.spectra.length = 36 := by decide +kernel

/-- Flatten the histogram in colour-major order, with spectra in `SpectrumData` order. -/
def labelEquiv : Fin 9 × Fin 36 ≃ Column := finProdFinEquiv

def vertex (c : Column) : Fin 9 := (labelEquiv.symm c).1

def spectrum (c : Column) : SpectrumData.Spectrum :=
  SpectrumData.spectra.get (Fin.cast spectra_length.symm (labelEquiv.symm c).2)

def leftCoefficient (i : Fin 3) (c : Column) : ℤ :=
  if (vertex c).val / 3 = i.val then 1 else 0

def rightCoefficient (j : Fin 3) (c : Column) : ℤ :=
  if (vertex c).val % 3 = j.val then 1 else 0

/-- Signed mass at an edge, positive at its lower endpoint. -/
def reciprocalCoefficient (e : Fin 18) (c : Column) : ℤ :=
  ∑ i : Fin 4, if incident (vertex c) i = e then
    if (edge e).1 = vertex c then SpectrumData.coord i (spectrum c)
    else -(SpectrumData.coord i (spectrum c) : ℤ) else 0

/-- The mass assigned to this column at the upper endpoints of edges. -/
def upperCoefficient (c : Column) : ℤ :=
  ∑ i : Fin 4, if (edge (incident (vertex c) i)).2 = vertex c then
    (SpectrumData.coord i (spectrum c) : ℤ) else 0

/-- Three first-colour margins, two second-colour margins, seventeen signed edge
rows, and the total upper-endpoint mass. -/
def reducedMatrix : Matrix Constraint Column ℤ := fun r c =>
  if h : r.val < 3 then leftCoefficient ⟨r.val, h⟩ c
  else if h : r.val < 5 then rightCoefficient ⟨r.val - 3, by omega⟩ c
  else if h : r.val < 22 then reciprocalCoefficient ⟨r.val - 5, by omega⟩ c
  else upperCoefficient c

def target (m : ℤ) (r : Constraint) : ℤ :=
  if r.val < 5 then 2 * m else if r.val < 22 then 0 else 15 * m

private def pivots : List Column :=
  [226, 282, 303, 290, 104, 14, 163, 309, 280, 32, 107, 27,
    215, 230, 300, 15, 119, 208, 213, 186, 265, 120, 88]

private def columnOrder : List Column :=
  pivots ++ (List.finRange 324).filter (fun c => !pivots.contains c)

private theorem columnOrder_length : columnOrder.length = 324 := by decide +kernel
private theorem columnOrder_nodup : columnOrder.Nodup := by decide +kernel

private def orderedColumn (c : Column) : Column :=
  columnOrder.get (Fin.cast columnOrder_length.symm c)

private theorem orderedColumn_injective : Function.Injective orderedColumn := by
  intro i j h
  exact (Fin.cast_injective _) (columnOrder_nodup.injective_get h)

/-- The pivot coordinates followed by the remaining coordinates in increasing order. -/
noncomputable def columnOrderEquiv : Constraint ⊕ Fin 301 ≃ Column :=
  finSumFinEquiv.trans
    (Equiv.ofBijective orderedColumn ⟨orderedColumn_injective,
      Finite.surjective_of_injective orderedColumn_injective⟩)

def pivotColumn (i : Constraint) : Column := orderedColumn (Fin.castAdd 301 i)

def freeColumn (i : Fin 301) : Column := orderedColumn (Fin.natAdd 23 i)

@[simp] theorem columnOrderEquiv_inl (i : Constraint) :
    columnOrderEquiv (Sum.inl i) = pivotColumn i := rfl

@[simp] theorem columnOrderEquiv_inr (i : Fin 301) :
    columnOrderEquiv (Sum.inr i) = freeColumn i := rfl

def pivotMatrix : Matrix Constraint Constraint ℤ := fun i j => reducedMatrix i (pivotColumn j)

def freeMatrix : Matrix Constraint (Fin 301) ℤ := fun i j => reducedMatrix i (freeColumn j)

/-- An integer inverse of the pivot minor, checked in both orders below. -/
def pivotInverse : Matrix Constraint Constraint ℤ := ![
  ![-4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 3, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, -5, -1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, -2, 1, 0, 1],
  ![2, 0, -14, -2, 8, 0, 0, 0, 0, -10, 0, -16, -3, 0, 0, 0, -2, -2, -2, -3, -5, 0, 0],
  ![1, 0, -4, -1, 1, 0, 0, 0, 0, -5, 0, -5, -1, 0, 0, 0, -1, -1, -1, 0, -1, 0, 0],
  ![4, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, -4, 0, -1, -3, 0, 0, 0, 0, -6, 0, 0, 0],
  ![-1, 0, 0, -3, -2, 1, 1, 0, 1, 2, 1, 2, 1, 0, 0, 0, 1, 1, 1, -1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![-1, 0, 6, 1, -3, 0, 0, 0, 0, 5, 0, 7, 1, 0, 0, 0, 1, 1, 1, 1, 2, 0, 0],
  ![1, 0, 0, 9, 2, -2, -2, -2, -2, -1, -2, -1, -2, 0, 0, 0, -1, -2, -2, 4, -2, 0, -2],
  ![0, 0, 5, 1, 0, 0, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, -1],
  ![-3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 1, 2, 0, 0, 0, 0, 4, 0, 0, 0],
  ![0, 0, -10, -3, 0, 1, 2, 0, 0, -1, 2, -3, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 2],
  ![4, 9, 10, -4, 0, 0, 0, 0, 0, 3, 1, 0, 0, -1, -1, -1, 0, 0, 0, -5, 0, -1, -2],
  ![4, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, -4, 0, -1, -1, -1, 0, 0, 0, -2, 0, 0, 0],
  ![-2, 0, 13, 2, -7, 0, 0, 0, 0, 10, 0, 15, 3, 0, 0, 0, 2, 2, 2, 3, 4, 0, 0],
  ![1, 0, 5, 6, 2, -2, -2, 0, -1, 0, -2, 1, -1, 0, 0, 0, -1, -1, -1, 3, -1, 0, -2],
  ![1, 0, 0, -1, -3, 0, 0, 0, 0, -3, 0, -1, 0, 0, 0, 0, -1, -1, 0, 3, 0, 0, 0],
  ![-8, -12, -15, 8, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 7, 0, 2, 3],
  ![0, -4, -5, 0, 0, 0, 0, 0, 0, -3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
  ![4, 8, 10, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, -1, -1, 0, 0, 0, -4, 0, -1, -2],
  ![-1, 0, 0, -4, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, -3, 1, 0, 1],
  ![-1, 0, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 1, 0, -3, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0]]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem pivot_right_entries : ∀ i j : Constraint,
    (pivotMatrix * pivotInverse) i j = (1 : Matrix Constraint Constraint ℤ) i j := by
  simp only [Matrix.mul_apply, Matrix.one_apply]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem pivot_left_entries : ∀ i j : Constraint,
    (pivotInverse * pivotMatrix) i j = (1 : Matrix Constraint Constraint ℤ) i j := by
  simp only [Matrix.mul_apply, Matrix.one_apply]
  decide +kernel

theorem pivot_right_inverse : pivotMatrix * pivotInverse = 1 :=
  funext fun i => funext (pivot_right_entries i)

theorem pivot_left_inverse : pivotInverse * pivotMatrix = 1 :=
  funext fun i => funext (pivot_left_entries i)

theorem reduced_mulVec (x : Column → ℤ) :
    (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x =
      pivotMatrix *ᵥ (x ∘ pivotColumn) + freeMatrix *ᵥ (x ∘ freeColumn) := by
  funext r
  change (∑ c, reducedMatrix r c * x c) =
    (∑ i, pivotMatrix r i * x (pivotColumn i)) + ∑ j, freeMatrix r j * x (freeColumn j)
  rw [← columnOrderEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

/-- Fill the pivot coordinates of an arbitrary integer right-hand side. -/
noncomputable def complete (b : Constraint → ℤ) (f : Fin 301 → ℤ) : Column → ℤ :=
  Sum.elim (pivotInverse *ᵥ (b - freeMatrix *ᵥ f)) f ∘ columnOrderEquiv.symm

@[simp] theorem complete_pivot (b : Constraint → ℤ) (f : Fin 301 → ℤ) (i : Constraint) :
    complete b f (pivotColumn i) = (pivotInverse *ᵥ (b - freeMatrix *ᵥ f)) i := by
  rw [← columnOrderEquiv_inl]
  simp only [complete, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem complete_free (b : Constraint → ℤ) (f : Fin 301 → ℤ) (i : Fin 301) :
    complete b f (freeColumn i) = f i := by
  rw [← columnOrderEquiv_inr]
  simp only [complete, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem complete_solves (b : Constraint → ℤ) (f : Fin 301 → ℤ) :
    (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ complete b f = b := by
  have hp : complete b f ∘ pivotColumn = pivotInverse *ᵥ (b - freeMatrix *ᵥ f) :=
    funext (complete_pivot b f)
  have hf : complete b f ∘ freeColumn = f := funext (complete_free b f)
  rw [reduced_mulVec, hp, hf, Matrix.mulVec_mulVec, pivot_right_inverse, Matrix.one_mulVec]
  exact sub_add_cancel _ _

theorem complete_unique {x : Column → ℤ} {b : Constraint → ℤ}
    (hx : (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x = b) :
    complete b (x ∘ freeColumn) = x := by
  have hp : pivotMatrix *ᵥ (x ∘ pivotColumn) = b - freeMatrix *ᵥ (x ∘ freeColumn) :=
    eq_sub_of_add_eq (reduced_mulVec x ▸ hx)
  have hp' := congrArg (pivotInverse.mulVec) hp
  rw [Matrix.mulVec_mulVec, pivot_left_inverse, Matrix.one_mulVec] at hp'
  funext c
  obtain ⟨a, rfl⟩ := columnOrderEquiv.surjective c
  cases a with
  | inl i =>
    rw [columnOrderEquiv_inl, complete_pivot, ← hp']
    rfl
  | inr j => simp

/-- Every solution of the reduced integer system is determined by its 301 free coordinates. -/
noncomputable def reducedSolutionEquiv (b : Constraint → ℤ) :
    (Fin 301 → ℤ) ≃ {x : Column → ℤ // (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x = b} where
  toFun f := ⟨complete b f, complete_solves b f⟩
  invFun x := x.val ∘ freeColumn
  left_inv f := funext (complete_free b f)
  right_inv x := Subtype.ext (complete_unique x.property)

def leftMass (x : Column → ℤ) (i : Fin 3) : ℤ :=
  ∑ c, leftCoefficient i c * x c

def rightMass (x : Column → ℤ) (j : Fin 3) : ℤ :=
  ∑ c, rightCoefficient j c * x c

def reciprocalMass (x : Column → ℤ) (e : Fin 18) : ℤ :=
  ∑ c, reciprocalCoefficient e c * x c

def upperMass (x : Column → ℤ) : ℤ :=
  ∑ c, upperCoefficient c * x c

/-- The three row margins, three column margins, and eighteen reciprocal edges
of Lemma 5.7, before removing the redundant margin and saturating the system. -/
def RawConstraints (m : ℤ) (x : Column → ℤ) : Prop :=
  (∀ i, leftMass x i = 2 * m) ∧ (∀ j, rightMass x j = 2 * m) ∧
    (∀ e, reciprocalMass x e = 0)

private theorem leftCoefficient_sum (c : Column) : (∑ i, leftCoefficient i c) = 1 := by
  let i₀ : Fin 3 := ⟨(vertex c).val / 3, by have := (vertex c).isLt; omega⟩
  have heq (i : Fin 3) : (vertex c).val / 3 = i.val ↔ i₀ = i := by
    change i₀.val = i.val ↔ i₀ = i
    exact Fin.val_inj
  simp [leftCoefficient, heq]

private theorem rightCoefficient_sum (c : Column) : (∑ j, rightCoefficient j c) = 1 := by
  let j₀ : Fin 3 := ⟨(vertex c).val % 3, by omega⟩
  have heq (j : Fin 3) : (vertex c).val % 3 = j.val ↔ j₀ = j := by
    change j₀.val = j.val ↔ j₀ = j
    exact Fin.val_inj
  simp [rightCoefficient, heq]

theorem leftMass_sum (x : Column → ℤ) : (∑ i, leftMass x i) = ∑ c, x c := by
  simp only [leftMass]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, leftCoefficient_sum, one_mul]

theorem rightMass_sum (x : Column → ℤ) : (∑ j, rightMass x j) = ∑ c, x c := by
  simp only [rightMass]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, rightCoefficient_sum, one_mul]

private theorem incident_endpoint_partition : ∀ (v : Fin 9) (i : Fin 4),
    (edge (incident v i)).1 = v ↔ (edge (incident v i)).2 ≠ v := by
  decide +kernel

private theorem spectrum_sum : ∀ s : Fin 36,
    (∑ i : Fin 4, (SpectrumData.coord i (SpectrumData.spectra.get (Fin.cast spectra_length.symm s)) : ℤ)) =
      5 := by
  decide +kernel

theorem upperCoefficient_relation (c : Column) :
    (∑ e, reciprocalCoefficient e c) + 2 * upperCoefficient c = 5 := by
  unfold reciprocalCoefficient upperCoefficient
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin 4, (SpectrumData.coord i (spectrum c) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have h := incident_endpoint_partition (vertex c) i
      split_ifs <;> omega
    _ = 5 := spectrum_sum _

/-- Twice the upper mass plus the signed edge imbalance counts every slot once. -/
theorem upperMass_relation (x : Column → ℤ) :
    (∑ e, reciprocalMass x e) + 2 * upperMass x = 5 * ∑ c, x c := by
  simp only [reciprocalMass, upperMass]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul, ← mul_assoc, ← add_mul, upperCoefficient_relation]

private theorem rightMass_last {m : ℤ} {x : Column → ℤ}
    (hl : ∀ i, leftMass x i = 2 * m) (hr : ∀ j : Fin 2, rightMass x j.castSucc = 2 * m) :
    rightMass x (Fin.last 2) = 2 * m := by
  have he := (rightMass_sum x).trans (leftMass_sum x).symm
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at he
  simp only [hr, hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  omega

private theorem reciprocalMass_last {m : ℤ} {x : Column → ℤ}
    (hl : ∀ i, leftMass x i = 2 * m) (he : ∀ e : Fin 17, reciprocalMass x e.castSucc = 0)
    (hu : upperMass x = 15 * m) :
    reciprocalMass x (Fin.last 17) = 0 := by
  have h := upperMass_relation x
  rw [← leftMass_sum x, Fin.sum_univ_castSucc] at h
  simp only [hl, he, hu, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- The balanced fibre is unchanged by the integer row replacement. -/
theorem reduced_iff_raw (m : ℤ) (x : Column → ℤ) :
    (reducedMatrix : Matrix Constraint Column ℤ) *ᵥ x = target m ↔ RawConstraints m x := by
  unfold RawConstraints
  constructor
  · intro hx
    have hl (i : Fin 3) : leftMass x i = 2 * m := by
      have h := congrFun hx (⟨i.val, by omega⟩ : Constraint)
      simpa only [Matrix.mulVec, dotProduct, reducedMatrix, target, dif_pos i.isLt,
        if_pos (show i.val < 5 by omega), leftMass, Fin.eta] using h
    have hr (j : Fin 2) : rightMass x j.castSucc = 2 * m := by
      let r : Constraint := ⟨j.val + 3, by omega⟩
      have h := congrFun hx r
      have h3 : ¬r.val < 3 := by dsimp [r]; omega
      have h5 : r.val < 5 := by dsimp [r]; omega
      have hj : (⟨r.val - 3, by omega⟩ : Fin 3) = j.castSucc := by
        ext; dsimp [r]; omega
      simpa only [Matrix.mulVec, dotProduct, reducedMatrix, target, dif_neg h3,
        dif_pos h5, if_pos h5, hj, rightMass] using h
    have he (e : Fin 17) : reciprocalMass x e.castSucc = 0 := by
      let r : Constraint := ⟨e.val + 5, by omega⟩
      have h := congrFun hx r
      have h3 : ¬r.val < 3 := by dsimp [r]; omega
      have h5 : ¬r.val < 5 := by dsimp [r]; omega
      have h22 : r.val < 22 := by dsimp [r]; omega
      have he : (⟨r.val - 5, by omega⟩ : Fin 18) = e.castSucc := by
        ext; dsimp [r]; omega
      simpa only [Matrix.mulVec, dotProduct, reducedMatrix, target, dif_neg h3,
        dif_neg h5, dif_pos h22, if_neg h5, if_pos h22, he, reciprocalMass] using h
    have hu : upperMass x = 15 * m := by
      have h := congrFun hx (22 : Constraint)
      simpa only [Matrix.mulVec, dotProduct, reducedMatrix, target, upperMass, dif_neg
        (show ¬(22 : Constraint).val < 3 by decide), dif_neg (show ¬(22 : Constraint).val < 5 by decide),
        dif_neg (show ¬(22 : Constraint).val < 22 by decide),
        if_neg (show ¬(22 : Constraint).val < 5 by decide),
        if_neg (show ¬(22 : Constraint).val < 22 by decide)] using h
    exact ⟨hl, Fin.lastCases (rightMass_last hl hr) hr, Fin.lastCases (reciprocalMass_last hl he hu) he⟩
  · rintro ⟨hl, hr, he⟩
    have hu : upperMass x = 15 * m := by
      have h := upperMass_relation x
      rw [← leftMass_sum x] at h
      simp only [he, hl, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
      omega
    funext r
    simp only [Matrix.mulVec, dotProduct, reducedMatrix, target]
    by_cases h3 : r.val < 3
    · simpa only [dif_pos h3, if_pos (show r.val < 5 by omega), leftMass] using hl ⟨r.val, h3⟩
    by_cases h5 : r.val < 5
    · simpa only [dif_neg h3, dif_pos h5, if_pos h5, rightMass] using hr ⟨r.val - 3, by omega⟩
    by_cases h22 : r.val < 22
    · simpa only [dif_neg h3, dif_neg h5, dif_pos h22, if_neg h5, if_pos h22, reciprocalMass] using
        he ⟨r.val - 5, by omega⟩
    · simpa only [dif_neg h3, dif_neg h5, dif_neg h22, if_neg h5, if_neg h22, upperMass] using hu

/-- The full balanced integer lattice has exactly 301 unconstrained integer coordinates. -/
noncomputable def solutionEquiv (m : ℤ) : (Fin 301 → ℤ) ≃ {x : Column → ℤ // RawConstraints m x} :=
  (reducedSolutionEquiv (target m)).trans
    (Equiv.subtypeEquivRight fun x => reduced_iff_raw m x)

end QEDE060.SpectralLattice
