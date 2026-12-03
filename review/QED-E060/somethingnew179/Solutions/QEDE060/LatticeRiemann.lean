import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating step functions on a shifted lattice

A lattice index has one half-open box as its fibre. Each box has the same
volume, so a scaled finite sum is the integral of a step function.
-/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace QEDE060.LatticeRiemann

variable {κ : Type*}

/-- The integer labels of the shifted grid boxes. -/
noncomputable def floorIndex (t : ℝ) (a x : κ → ℝ) : κ → ℤ :=
  fun i => ⌊t * x i + a i⌋

/-- The lower corner of an indexed grid box. -/
noncomputable def latticePoint (t : ℝ) (a : κ → ℝ) (k : κ → ℤ) : κ → ℝ :=
  fun i => ((k i : ℝ) - a i) / t

/-- Round each coordinate down to the shifted lattice. -/
noncomputable def quantize (t : ℝ) (a x : κ → ℝ) : κ → ℝ :=
  latticePoint t a (floorIndex t a x)

theorem abs_quantize_sub_lt {t : ℝ} (ht : 0 < t) (a x : κ → ℝ) (i : κ) :
    |quantize t a x i - x i| < 1 / t := by
  have he : x i - quantize t a x i =
      (t * x i + a i - (⌊t * x i + a i⌋ : ℝ)) / t := by
    unfold quantize latticePoint floorIndex
    field_simp [ht.ne']
    ring
  have hn : 0 ≤ t * x i + a i - (⌊t * x i + a i⌋ : ℝ) :=
    sub_nonneg.mpr (Int.floor_le _)
  rw [abs_sub_comm, he, abs_of_nonneg (div_nonneg hn ht.le)]
  exact div_lt_div_of_pos_right (by linarith only [Int.lt_floor_add_one (t * x i + a i)]) ht

theorem abs_quantize_sub_le {t : ℝ} (ht : 0 < t) (a x : κ → ℝ) (i : κ) :
    |quantize t a x i - x i| ≤ 1 / t :=
  (abs_quantize_sub_lt ht a x i).le

theorem tendsto_quantize_of_tendsto_atTop {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (a : ι → κ → ℝ) (x : κ → ℝ) :
    Tendsto (fun n => quantize (t n) (a n) x) l (𝓝 x) := by
  apply tendsto_pi_nhds.2
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun n => 1 / t n) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with n hn
    simpa only [Real.norm_eq_abs] using abs_quantize_sub_le hn (a n) x i
  · simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht

/-- The points rounding to one given integer label. -/
def floorFibre (t : ℝ) (a : κ → ℝ) (k : κ → ℤ) : Set (κ → ℝ) :=
  floorIndex t a ⁻¹' {k}

theorem floorFibre_eq_box {t : ℝ} (ht : 0 < t) (a : κ → ℝ) (k : κ → ℤ) :
    floorFibre t a k =
      Set.pi Set.univ (fun i => Ico (latticePoint t a k i) (((k i : ℝ) + 1 - a i) / t)) := by
  ext x
  simp only [floorFibre, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Ico]
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [floorIndex, Int.floor_eq_iff, latticePoint, div_le_iff₀ ht, lt_div_iff₀ ht, mul_comm (x i) t]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

variable [Fintype κ]

theorem measurable_floorIndex (t : ℝ) (a : κ → ℝ) : Measurable (floorIndex t a) := by
  apply measurable_pi_lambda
  intro i
  exact (((continuous_const.mul (continuous_apply i)).add continuous_const).measurable).floor

theorem measurableSet_floorFibre (t : ℝ) (a : κ → ℝ) (k : κ → ℤ) :
    MeasurableSet (floorFibre t a k) :=
  measurable_floorIndex t a (measurableSet_singleton k)

theorem volume_floorFibre {t : ℝ} (ht : 0 < t) (a : κ → ℝ) (k : κ → ℤ) :
    volume (floorFibre t a k) = ENNReal.ofReal ((1 / t) ^ Fintype.card κ) := by
  have hwidth (i : κ) : ((k i : ℝ) + 1 - a i) / t - latticePoint t a k i = 1 / t := by
    unfold latticePoint
    rw [← sub_div]
    congr 1
    ring
  rw [floorFibre_eq_box ht, Real.volume_pi_Ico]
  simp only [hwidth, prod_const, card_univ, ENNReal.ofReal_pow (div_nonneg zero_le_one ht.le)]

theorem volumeReal_floorFibre {t : ℝ} (ht : 0 < t) (a : κ → ℝ) (k : κ → ℤ) :
    volume.real (floorFibre t a k) = (1 / t) ^ Fintype.card κ := by
  rw [measureReal_def, volume_floorFibre ht, ENNReal.toReal_ofReal (by positivity)]

private theorem floorStep_eq_sum_indicators (t : ℝ) (a : κ → ℝ) (s : Finset (κ → ℤ))
    (w : (κ → ℤ) → ℝ) (hs : ∀ k ∉ s, w k = 0) :
    (fun x => w (floorIndex t a x)) =
      fun x => ∑ k ∈ s, (floorFibre t a k).indicator (fun _ => w k) x := by
  classical
  funext x
  simp only [indicator, floorFibre, Set.mem_preimage, Set.mem_singleton_iff, sum_ite_eq]
  split
  · rfl
  · exact hs _ (by assumption)

private theorem integrable_floorIndicator {t : ℝ} (ht : 0 < t)
    (a : κ → ℝ) (k : κ → ℤ) (w : ℝ) :
    Integrable ((floorFibre t a k).indicator (fun _ => w)) := by
  have hfinite : volume (floorFibre t a k) ≠ ∞ := by
    rw [volume_floorFibre ht]
    exact ENNReal.ofReal_ne_top
  exact (integrableOn_const hfinite).integrable_indicator (measurableSet_floorFibre t a k)

theorem integrable_floorStep {t : ℝ} (ht : 0 < t) (a : κ → ℝ) (s : Finset (κ → ℤ))
    (w : (κ → ℤ) → ℝ) (hs : ∀ k ∉ s, w k = 0) :
    Integrable (fun x => w (floorIndex t a x)) := by
  rw [floorStep_eq_sum_indicators t a s w hs]
  exact integrable_finsetSum s fun k _ => integrable_floorIndicator ht a k (w k)

/-- Integrating a finitely supported lattice weight counts each cell once. -/
theorem integral_floorStep {t : ℝ} (ht : 0 < t) (a : κ → ℝ) (s : Finset (κ → ℤ))
    (w : (κ → ℤ) → ℝ) (hs : ∀ k ∉ s, w k = 0) :
    ∫ x, w (floorIndex t a x) = (1 / t) ^ Fintype.card κ * ∑ k ∈ s, w k := by
  rw [floorStep_eq_sum_indicators t a s w hs,
    integral_finsetSum s (fun k _ => integrable_floorIndicator ht a k (w k)), mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integral_indicator_const _ (measurableSet_floorFibre t a k), volumeReal_floorFibre ht]
  rfl

/-- A dominated pointwise limit of grid step functions is the limit of their
volume-scaled sums. The scale and shift can vary with the index. -/
theorem tendsto_scaled_sum_of_dominated_convergence
    (t : ℕ → ℝ) (a : ℕ → κ → ℝ) (s : ℕ → Finset (κ → ℤ)) (w : ℕ → (κ → ℤ) → ℝ)
    (ht : ∀ n, 0 < t n) (hs : ∀ n k, k ∉ s n → w n k = 0)
    {f bound : (κ → ℝ) → ℝ} (hbound : Integrable bound)
    (hdom : ∀ n, ∀ᵐ x, |w n (floorIndex (t n) (a n) x)| ≤ bound x)
    (hpoint : ∀ᵐ x, Tendsto (fun n => w n (floorIndex (t n) (a n) x)) atTop (𝓝 (f x))) :
    Tendsto (fun n => (1 / t n) ^ Fintype.card κ * ∑ k ∈ s n, w n k) atTop (𝓝 (∫ x, f x)) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n x => w n (floorIndex (t n) (a n) x)) bound
    (fun n => (integrable_floorStep (ht n) (a n) (s n) (w n) (hs n)).aestronglyMeasurable)
    hbound (by simpa only [Real.norm_eq_abs] using hdom) hpoint
  simpa only [integral_floorStep (ht _) (a _) (s _) (w _) (hs _)] using h

/-- A standard integrable dominator for Gaussian lattice sums. -/
theorem integrable_productGaussian {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : κ → ℝ => Real.exp (-c * ∑ i, x i ^ 2)) := by
  simp_rw [mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (f := fun (_ : κ) (y : ℝ) => Real.exp (-c * y ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hc)

theorem integral_productGaussian (c : ℝ) :
    ∫ x : κ → ℝ, Real.exp (-c * ∑ i, x i ^ 2) =
      (Real.sqrt (Real.pi / c)) ^ Fintype.card κ := by
  simp_rw [mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun y : ℝ => Real.exp (-c * y ^ 2)), integral_gaussian]

end QEDE060.LatticeRiemann
