import Mathlib.Analysis.Matrix.Order
import Solutions.QEDE060.LatticeRiemann

/-!
# A Gaussian integral with a positive definite matrix

The positive square root makes the quadratic form a sum of squares. Its
determinant gives the volume factor in the linear change of variables.
-/

open Finset Matrix MeasureTheory
open scoped MatrixOrder

namespace QEDE060

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian with precision matrix `H`. -/
noncomputable def matrixGaussian (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct x (H *ᵥ x))

private noncomputable def standardGaussian (x : ι → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ i, x i ^ 2)

omit [DecidableEq ι] in
private theorem continuous_standardGaussian : Continuous (standardGaussian (ι := ι)) := by
  unfold standardGaussian
  apply Real.continuous_exp.comp
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

private theorem sqrt_quadratic {H : Matrix ι ι ℝ} (hH : H.PosDef) (x : ι → ℝ) :
    dotProduct x (H *ᵥ x) = ∑ i, ((CFC.sqrt H) *ᵥ x) i ^ 2 := by
  have hsq : CFC.sqrt H * CFC.sqrt H = H :=
    CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hT : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
  calc
    _ = dotProduct x (CFC.sqrt H *ᵥ (CFC.sqrt H *ᵥ x)) := by
      rw [mulVec_mulVec, hsq]
    _ = dotProduct (x ᵥ* CFC.sqrt H) (CFC.sqrt H *ᵥ x) :=
      dotProduct_mulVec _ _ _
    _ = _ := by
      rw [← Matrix.mulVec_transpose, hT]
      simp only [dotProduct, pow_two]

private theorem matrixGaussian_eq_comp {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    matrixGaussian H = standardGaussian ∘ Matrix.toLin' (CFC.sqrt H) := by
  funext x
  change Real.exp (-(1 / 2 : ℝ) * dotProduct x (H *ᵥ x)) =
    Real.exp (-(1 / 2 : ℝ) * ∑ i, ((CFC.sqrt H) *ᵥ x) i ^ 2)
  rw [sqrt_quadratic hH]

private theorem map_sqrt_volume {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    Measure.map (Matrix.toLin' (CFC.sqrt H)) volume =
      ENNReal.ofReal ((Real.sqrt H.det)⁻¹) • volume := by
  have hpos : 0 < Real.sqrt H.det := Real.sqrt_pos.2 hH.det_pos
  have hdet : (CFC.sqrt H).det = Real.sqrt H.det := by
    simpa only [RCLike.sqrt_real] using hH.posSemidef.det_sqrt
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet.trans_ne hpos.ne'), hdet]
  simp [abs_of_pos hpos]

theorem integrable_matrixGaussian {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    Integrable (matrixGaussian H) := by
  rw [matrixGaussian_eq_comp hH]
  have h : Integrable standardGaussian (Measure.map (Matrix.toLin' (CFC.sqrt H)) volume) := by
    rw [map_sqrt_volume hH]
    exact (LatticeRiemann.integrable_productGaussian (κ := ι) (c := 1 / 2) (by norm_num)).smul_measure
      ENNReal.ofReal_ne_top
  exact h.comp_measurable (Matrix.toLin' (CFC.sqrt H)).continuous_on_pi.measurable

/-- The positive definite Gaussian integral on the coordinate space. -/
theorem integral_matrixGaussian {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (∫ x, matrixGaussian H x) = (Real.sqrt (2 * Real.pi)) ^ Fintype.card ι / Real.sqrt H.det := by
  have hm : Measurable (Matrix.toLin' (CFC.sqrt H)) :=
    (Matrix.toLin' (CFC.sqrt H)).continuous_on_pi.measurable
  have hscale : 0 ≤ (Real.sqrt H.det)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ = ∫ y, standardGaussian y ∂Measure.map (Matrix.toLin' (CFC.sqrt H)) volume := by
      rw [matrixGaussian_eq_comp hH]
      exact (integral_map hm.aemeasurable continuous_standardGaussian.aestronglyMeasurable).symm
    _ = (Real.sqrt H.det)⁻¹ * ∫ y : ι → ℝ, standardGaussian y := by
      rw [map_sqrt_volume hH, integral_smul_measure, ENNReal.toReal_ofReal hscale, smul_eq_mul]
    _ = _ := by
      unfold standardGaussian
      rw [LatticeRiemann.integral_productGaussian,
        show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      rw [div_eq_mul_inv, mul_comm]

end QEDE060
