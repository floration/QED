import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Solutions.QEDE060.SpectrumData
import Solutions.QEDE060.UniformHessianData

/-!
# The uniform Hessian certificate for QED-E060

The three zero-sum spectrum modes diagonalize the row covariance. The edge
quadratic is certified by an integer sum of weighted squares after adding the
squares of the six tangent constraints.
-/

open scoped BigOperators

namespace QEDE060.UniformHessian

/-- The nonconstant rows of the four-point Walsh matrix. -/
def mode : Fin 3 → Fin 4 → ℤ := ![
  ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

def eigenvalue : Fin 3 → ℚ := ![11 / 12, 11 / 12, 229 / 180]

def uniformCovariance (i j : Fin 4) : ℚ :=
  (SpectrumData.spectra.map fun s => (SpectrumData.weight s : ℚ) *
    ((SpectrumData.coord i s : ℚ) - 5 / 4) * ((SpectrumData.coord j s : ℚ) - 5 / 4)).sum /
  (SpectrumData.spectra.map fun s => (SpectrumData.weight s : ℚ)).sum

/-- Exact uniform covariance, with common denominator 720. -/
def covarianceNumerator : Fin 4 → Fin 4 → ℤ := ![
  ![559, -229, -229, -101], ![-229, 559, -101, -229],
  ![-229, -101, 559, -229], ![-101, -229, -229, 559]]

set_option maxHeartbeats 1500000 in
theorem uniformCovariance_eq : ∀ i j,
    uniformCovariance i j = (covarianceNumerator i j : ℚ) / 720 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem covariance_modes : ∀ (k : Fin 3) (i : Fin 4),
    ∑ j, uniformCovariance i j * (mode k j : ℚ) = eigenvalue k * (mode k i : ℚ) := by
  decide +kernel

/-- The inverse on the zero-sum subspace, extended by zero on the constant vector. -/
def inverseCovariance (i j : Fin 4) : ℚ :=
  ∑ k, (mode k i : ℚ) * (mode k j : ℚ) / (4 * eigenvalue k)

set_option maxHeartbeats 1500000 in
theorem covariance_inverse : ∀ (i k : Fin 4),
    ∑ j, uniformCovariance i j * inverseCovariance j k = (if i = k then 1 else 0) - 1 / 4 := by
  decide +kernel

/-- Lexicographically ordered allowed undirected edges between the nine color pairs. -/
def edge : Fin 18 → Fin 9 × Fin 9 := ![
  (0, 4), (0, 5), (0, 7), (0, 8), (1, 3), (1, 5), (1, 6), (1, 8),
  (2, 3), (2, 4), (2, 6), (2, 7), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7)]

/-- The incident edges in the lexicographic order of the four neighboring color pairs. -/
def incident : Fin 9 → Fin 4 → Fin 18 := ![
  ![0, 1, 2, 3], ![4, 5, 6, 7], ![8, 9, 10, 11], ![4, 8, 12, 13],
  ![0, 9, 14, 15], ![1, 5, 16, 17], ![6, 10, 14, 16], ![2, 11, 12, 17], ![3, 7, 13, 15]]

private def otherColor (c k : ℕ) : ℕ := if k < c then k else k + 1

/-- The slot uses the increasing alternative first and second colors. -/
theorem incident_order : ∀ (v : Fin 9) (j : Fin 4),
    let nbr := 3 * otherColor (v.val / 3) (j.val / 2) + otherColor (v.val % 3) (j.val % 2)
    let e := edge (incident v j)
    (e.1 = v ∧ e.2.val = nbr) ∨ (e.2 = v ∧ e.1.val = nbr) := by
  decide +kernel

private def degreeEntry (v : Fin 9) (e : Fin 18) : ℤ :=
  ∑ k, if incident v k = e then 1 else 0

private def signedEntry (vk : Fin 9 × Fin 3) (e : Fin 18) : ℤ :=
  ∑ k, if incident vk.1 k = e then mode vk.2 k else 0

/-- The incidence constraints preserving the three row and three column sums. -/
def tangentEntry (a : Fin 6) (e : Fin 18) : ℤ :=
  let color := if a.val < 3 then (fun v : Fin 9 => v.val / 3) else (fun v : Fin 9 => v.val % 3)
  (if color (edge e).1 = a.val % 3 then 1 else 0) +
  (if color (edge e).2 = a.val % 3 then 1 else 0)

/-- The three row modes of inverse covariance minus `(2/5) I`. -/
def curvature : Fin 3 → ℚ := ![38 / 55, 38 / 55, 442 / 1145]

theorem curvature_eq : ∀ k, curvature k = (eigenvalue k)⁻¹ - 2 / 5 := by
  decide +kernel

private def scaledModeWeight (k : Fin 3) : ℤ := if k = 2 then 218790 else 391590

private theorem scaledModeWeight_cast : ∀ k,
    (scaledModeWeight k : ℚ) = 251900 * (9 / 4) * curvature k := by
  decide +kernel

private def scaledEntry (e f : Fin 18) : ℤ :=
  (∑ vk : Fin 9 × Fin 3, scaledModeWeight vk.2 * signedEntry vk e * signedEntry vk f) -
  136026 * (∑ v, degreeEntry v e * degreeEntry v f) +
  (∑ a, 251900 * tangentEntry a e * tangentEntry a f) - (if e = f then 113355 else 0)

private def squareEntry (e f : Fin 18) : ℤ :=
  ∑ k, UniformHessianData.weight k * UniformHessianData.row k e * UniformHessianData.row k f

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem squareEntry_eq : ∀ e f,
    squareEntry e f = UniformHessianData.multiplier * scaledEntry e f := by
  decide +kernel

private theorem multiplier_pos : 0 < UniformHessianData.multiplier := by decide +kernel
private theorem weights_nonnegative : ∀ k, 0 ≤ UniformHessianData.weight k := by decide +kernel

/-- The quadratic expression for the negative Hessian at the uniform edge weights. -/
noncomputable def negativeHessian (u : Fin 18 → ℝ) : ℝ :=
  (∑ vk : Fin 9 × Fin 3, (9 / 4 : ℝ) * (curvature vk.2 : ℝ) *
    (∑ e, (signedEntry vk e : ℝ) * u e) ^ 2) -
  (27 / 50 : ℝ) * ∑ v, (∑ e, (degreeEntry v e : ℝ) * u e) ^ 2

private noncomputable def normSq (u : Fin 18 → ℝ) : ℝ := ∑ e, u e ^ 2

private noncomputable def tangentPenalty (u : Fin 18 → ℝ) : ℝ :=
  ∑ a, (∑ e, (tangentEntry a e : ℝ) * u e) ^ 2

/-- Expand a weighted sum of squares of linear forms by its matrix entries. -/
theorem weighted_square_expansion {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ)
    (A : I → J → ℝ) (u : J → ℝ) :
    ∑ i, w i * (∑ e, A i e * u e) ^ 2 =
      ∑ e, ∑ f, (∑ i, w i * A i e * A i f) * u e * u f := by
  calc
    _ = ∑ i, ∑ e, ∑ f, w i * A i e * A i f * u e * u f := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = ∑ e, ∑ f, ∑ i, w i * A i e * A i f * u e * u f := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_mul]

private theorem matrix_quad_nonnegative (u : Fin 18 → ℝ) :
    0 ≤ ∑ e, ∑ f, (scaledEntry e f : ℝ) * u e * u f := by
  have h : 0 ≤ ∑ k, (UniformHessianData.weight k : ℝ) *
      (∑ e, (UniformHessianData.row k e : ℝ) * u e) ^ 2 := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (by exact_mod_cast weights_nonnegative k) (sq_nonneg _)
  rw [weighted_square_expansion] at h
  have hcast (e f : Fin 18) :
      (∑ k, (UniformHessianData.weight k : ℝ) * (UniformHessianData.row k e : ℝ) *
        (UniformHessianData.row k f : ℝ)) =
      (UniformHessianData.multiplier : ℝ) * (scaledEntry e f : ℝ) := by
    simpa only [squareEntry, Int.cast_mul, Int.cast_sum] using
      congrArg (fun z : ℤ => (z : ℝ)) (squareEntry_eq e f)
  simp_rw [hcast, mul_assoc (UniformHessianData.multiplier : ℝ), ← Finset.mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (Int.cast_pos.mpr multiplier_pos)

private theorem scaledEntry_cast (e f : Fin 18) :
    (scaledEntry e f : ℝ) = 251900 * (
      (∑ vk : Fin 9 × Fin 3, (9 / 4 : ℝ) * (curvature vk.2 : ℝ) *
        (signedEntry vk e : ℝ) * (signedEntry vk f : ℝ)) -
      (27 / 50 : ℝ) * (∑ v, (degreeEntry v e : ℝ) * (degreeEntry v f : ℝ)) +
      (∑ a, (tangentEntry a e : ℝ) * (tangentEntry a f : ℝ)) - (if e = f then (9 / 20 : ℝ) else 0)) := by
  have hw (k : Fin 3) : (scaledModeWeight k : ℝ) = 251900 * (9 / 4 : ℝ) * (curvature k : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast] using
      congrArg (fun q : ℚ => (q : ℝ)) (scaledModeWeight_cast k)
  simp only [scaledEntry, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_ofNat,
    Finset.mul_sum, mul_add, mul_sub, hw]
  split <;> simp only [Int.cast_ofNat, Int.cast_zero]
  · ring_nf
  · ring_nf

private theorem scaledQuad_eq (u : Fin 18 → ℝ) :
    (∑ e, ∑ f, (scaledEntry e f : ℝ) * u e * u f) =
    251900 * (negativeHessian u + tangentPenalty u - (9 / 20 : ℝ) * normSq u) := by
  simp only [scaledEntry_cast, negativeHessian, tangentPenalty]
  simp_rw [mul_assoc (251900 : ℝ), ← Finset.mul_sum]
  congr 1
  have hdeg := weighted_square_expansion (fun _ : Fin 9 => (1 : ℝ))
    (fun v e => (degreeEntry v e : ℝ)) u
  have htan := weighted_square_expansion (fun _ : Fin 6 => (1 : ℝ))
    (fun a e => (tangentEntry a e : ℝ)) u
  simp only [one_mul] at hdeg htan
  have hdiag : (∑ e, ∑ f, (if e = f then (9 / 20 : ℝ) else 0) * u e * u f) =
      (9 / 20 : ℝ) * normSq u := by
    rw [normSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [weighted_square_expansion, hdeg, htan]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hdiag]
  simp only [mul_assoc, ← Finset.mul_sum]

/-- A rational sum-of-squares certificate bounds the uniform negative Hessian
on every edge direction preserving the overlap margins. -/
theorem negativeHessian_ge (u : Fin 18 → ℝ)
    (htangent : ∀ a, ∑ e, (tangentEntry a e : ℝ) * u e = 0) :
    (9 / 20 : ℝ) * (∑ e, u e ^ 2) ≤ negativeHessian u := by
  have h := matrix_quad_nonnegative u
  rw [scaledQuad_eq] at h
  have hp : tangentPenalty u = 0 := by simp [tangentPenalty, htangent]
  rw [hp, add_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by norm_num))

/-- The uniform negative Hessian strictly exceeds two fifths on every nonzero
edge direction preserving the overlap margins. -/
theorem negativeHessian_gt_two_fifths (u : Fin 18 → ℝ)
    (htangent : ∀ a, ∑ e, (tangentEntry a e : ℝ) * u e = 0) (hne : ∃ e, u e ≠ 0) :
    (2 / 5 : ℝ) * (∑ e, u e ^ 2) < negativeHessian u := by
  obtain ⟨e, he⟩ := hne
  have hs : 0 < ∑ j, u j ^ 2 :=
    (sq_pos_of_ne_zero he).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ e))
  exact (mul_lt_mul_of_pos_right (by norm_num : (2 / 5 : ℝ) < 9 / 20) hs).trans_le
    (negativeHessian_ge u htangent)

/-- The uniform degree change at a color pair. -/
noncomputable def degreeChange (u : Fin 18 → ℝ) (v : Fin 9) : ℝ :=
  (∑ k, u (incident v k)) / 5

/-- The uniform row change with its constant component removed. -/
noncomputable def rowDeviation (u : Fin 18 → ℝ) (v : Fin 9) (j : Fin 4) : ℝ :=
  u (incident v j) - (5 / 4 : ℝ) * degreeChange u v

/-- The quadratic of inverse covariance minus `(2/5) I` on a row. -/
noncomputable def rowEnergy (z : Fin 4 → ℝ) : ℝ :=
  (∑ i, ∑ j, (inverseCovariance i j : ℝ) * z i * z j) - (2 / 5 : ℝ) * ∑ i, z i ^ 2

private theorem inverseCovariance_curvature : ∀ (i j : Fin 4),
    ∑ k, (curvature k / 4) * (mode k i : ℚ) * (mode k j : ℚ) =
      inverseCovariance i j - (2 / 5) * (if i = j then 1 else 0) + 1 / 10 := by
  decide +kernel

/-- Restricted inverse covariance expressed in the three centered modes. -/
theorem rowEnergy_modes (z : Fin 4 → ℝ) (hz : ∑ j, z j = 0) :
    rowEnergy z = ∑ k, ((curvature k : ℝ) / 4) * (∑ j, (mode k j : ℝ) * z j) ^ 2 := by
  have hentry (i j : Fin 4) :
      ∑ k, ((curvature k : ℝ) / 4) * (mode k i : ℝ) * (mode k j : ℝ) =
        (inverseCovariance i j : ℝ) - (2 / 5 : ℝ) * (if i = j then 1 else 0) + 1 / 10 := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
      Rat.cast_ofNat, Rat.cast_intCast, apply_ite, Rat.cast_one, Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : ℝ)) (inverseCovariance_curvature i j)
  have hdiag : (∑ i, ∑ j, ((2 / 5 : ℝ) * if i = j then 1 else 0) * z i * z j) =
      (2 / 5 : ℝ) * ∑ i, z i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hconst : (∑ i, ∑ j, (1 / 10 : ℝ) * z i * z j) = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  rw [weighted_square_expansion]
  simp only [hentry, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hdiag, hconst, add_zero, rowEnergy]

/-- The row deviations have zero sum. -/
theorem rowDeviation_sum (u : Fin 18 → ℝ) (v : Fin 9) : ∑ j, rowDeviation u v j = 0 := by
  simp only [rowDeviation, degreeChange, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem signedEntry_sum (u : Fin 18 → ℝ) (v : Fin 9) (k : Fin 3) :
    ∑ e, (signedEntry (v, k) e : ℝ) * u e =
      ∑ j, (mode k j : ℝ) * u (incident v j) := by
  simp only [signedEntry, Int.cast_sum, Finset.sum_mul, apply_ite, Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem degreeEntry_sum (u : Fin 18 → ℝ) (v : Fin 9) :
    ∑ e, (degreeEntry v e : ℝ) * u e = ∑ j, u (incident v j) := by
  simp only [degreeEntry, Int.cast_sum, Finset.sum_mul, apply_ite, Int.cast_zero,
    Int.cast_one, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem mode_sum : ∀ k, ∑ j, mode k j = 0 := by decide +kernel

private theorem rowDeviation_mode (u : Fin 18 → ℝ) (v : Fin 9) (k : Fin 3) :
    ∑ j, (mode k j : ℝ) * rowDeviation u v j =
      ∑ e, (signedEntry (v, k) e : ℝ) * u e := by
  have h : (∑ j, (mode k j : ℝ)) = 0 := by exact_mod_cast mode_sum k
  rw [signedEntry_sum]
  simp only [rowDeviation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    h, zero_mul, sub_zero]

/-- The incidence certificate uses the row-deviation formula for the negative
Hessian at uniform edge weights. -/
theorem negativeHessian_rows (u : Fin 18 → ℝ) :
    negativeHessian u = 9 * (∑ v, rowEnergy (rowDeviation u v)) -
      (27 / 2 : ℝ) * ∑ v, degreeChange u v ^ 2 := by
  simp only [negativeHessian, Fintype.sum_prod_type, degreeEntry_sum, degreeChange,
    rowEnergy_modes _ (rowDeviation_sum u _), rowDeviation_mode]
  congr 1
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring

/-- Whether a vertex belongs to the specified overlap row or column. -/
def marginMember (a : Fin 6) (v : Fin 9) : Bool :=
  (if a.val < 3 then v.val / 3 else v.val % 3) == a.val % 3

private theorem tangentEntry_degree : ∀ a e,
    tangentEntry a e = ∑ v, if marginMember a v then degreeEntry v e else 0 := by
  decide +kernel

/-- Each edge constraint sums the degree changes in the corresponding overlap margin. -/
theorem tangentEntry_sum (u : Fin 18 → ℝ) (a : Fin 6) :
    ∑ e, (tangentEntry a e : ℝ) * u e =
      5 * ∑ v, if marginMember a v then degreeChange u v else 0 := by
  simp only [tangentEntry_degree, Int.cast_sum, Finset.sum_mul, apply_ite, Int.cast_zero,
    ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : marginMember a v
  · simp only [h, if_true, degreeEntry_sum, degreeChange]
    ring
  · simp [h]

private theorem mode_parseval (z : Fin 4 → ℝ) (hz : ∑ j, z j = 0) :
    ∑ k, (∑ j, (mode k j : ℝ) * z j) ^ 2 = 4 * ∑ j, z j ^ 2 := by
  have hmode : ∀ k j,
      mode k j = if k.val = 0 then (if j.val < 2 then 1 else -1)
        else if k.val = 1 then (if j.val % 2 = 0 then 1 else -1)
        else (if j.val = 0 ∨ j.val = 3 then 1 else -1) := by decide +kernel
  rw [Fin.sum_univ_four] at hz
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four]
  norm_num [hmode]
  nlinarith [congrArg (fun a : ℝ => a ^ 2) hz]

private theorem curvature_bounds : ∀ k, 0 ≤ curvature k ∧ curvature k ≤ 38 / 55 := by
  decide +kernel

/-- The uniform restricted inverse-covariance correction is bounded by its
largest eigenvalue on the zero-sum subspace. -/
theorem rowEnergy_le (z : Fin 4 → ℝ) (hz : ∑ j, z j = 0) :
    rowEnergy z ≤ (38 / 55 : ℝ) * ∑ j, z j ^ 2 := by
  rw [rowEnergy_modes z hz]
  calc
    _ ≤ ∑ k, ((38 / 55 : ℝ) / 4) * (∑ j, (mode k j : ℝ) * z j) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hc : (curvature k : ℝ) ≤ (38 / 55 : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_mono (curvature_bounds k).2 : (curvature k : ℝ) ≤ ((38 / 55 : ℚ) : ℝ))
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mode_parseval z hz]; ring

private theorem degreeEntry_total : ∀ e, ∑ v, degreeEntry v e = 2 := by decide +kernel

private theorem incident_norm_total (u : Fin 18 → ℝ) :
    ∑ v, ∑ j, u (incident v j) ^ 2 = 2 * ∑ e, u e ^ 2 := by
  have h (e : Fin 18) : ∑ v, (degreeEntry v e : ℝ) = 2 := by exact_mod_cast degreeEntry_total e
  simp_rw [← degreeEntry_sum (fun e => u e ^ 2)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, ← Finset.mul_sum]

private theorem rowDeviation_norm (u : Fin 18 → ℝ) (v : Fin 9) :
    (∑ j, rowDeviation u v j ^ 2) + (25 / 4 : ℝ) * degreeChange u v ^ 2 =
      ∑ j, u (incident v j) ^ 2 := by
  have hsum : ∑ j, u (incident v j) = 5 * degreeChange u v := by unfold degreeChange; ring
  have hcross : ∑ j, 2 * u (incident v j) * ((5 / 4 : ℝ) * degreeChange u v) =
      2 * (∑ j, u (incident v j)) * ((5 / 4 : ℝ) * degreeChange u v) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [rowDeviation, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hcross, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Centering each row gives the exact squared-norm decomposition of an edge direction. -/
theorem rowAndDegreeNorms (u : Fin 18 → ℝ) :
    (∑ v, ∑ j, rowDeviation u v j ^ 2) + (25 / 4 : ℝ) * (∑ v, degreeChange u v ^ 2) =
      2 * ∑ e, u e ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [rowDeviation_norm, incident_norm_total]

/-- The centered rows together have squared norm at most twice the edge norm. -/
theorem rowDeviation_norm_bound (u : Fin 18 → ℝ) :
    (∑ v, ∑ j, rowDeviation u v j ^ 2) ≤ 2 * ∑ e, u e ^ 2 := by
  have h : 0 ≤ ∑ v, degreeChange u v ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [rowAndDegreeNorms u]

/-- The squared degree change is at most eight twenty-fifths of the edge norm. -/
theorem degreeChange_norm_bound (u : Fin 18 → ℝ) :
    (∑ v, degreeChange u v ^ 2) ≤ (8 / 25 : ℝ) * ∑ e, u e ^ 2 := by
  have h : 0 ≤ ∑ v, ∑ j, rowDeviation u v j ^ 2 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith [rowAndDegreeNorms u]

/-- The uniform negative Hessian is bounded above on every edge direction. -/
theorem negativeHessian_le (u : Fin 18 → ℝ) :
    negativeHessian u ≤ (684 / 55 : ℝ) * ∑ e, u e ^ 2 := by
  have hrows : (∑ v, rowEnergy (rowDeviation u v)) ≤ (38 / 55 : ℝ) * ∑ v, ∑ j, rowDeviation u v j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => rowEnergy_le _ (rowDeviation_sum u v)
  have hd : 0 ≤ ∑ v, degreeChange u v ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [negativeHessian_rows]
  linarith [rowDeviation_norm_bound u]

end QEDE060.UniformHessian
