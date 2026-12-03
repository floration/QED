import Solutions.QEDE060.MatrixGaussian

/-!
# A discrete Laplace limit on a shifted lattice

The quadratic expansion controls the exponent at each fixed rescaled point.
A quadratic upper bound on the support provides an integrable majorant.
-/

open Filter Finset Matrix MeasureTheory
open scoped Topology

namespace QEDE060.DiscreteLaplace

open LatticeRiemann

variable {ι : Type*} [Fintype ι]

noncomputable def sumSquares (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def quadratic (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (H *ᵥ x)

theorem sumSquares_nonneg (x : ι → ℝ) : 0 ≤ sumSquares x :=
  sum_nonneg fun i _ => sq_nonneg (x i)

theorem sumSquares_smul (t : ℝ) (x : ι → ℝ) :
    sumSquares (t • x) = t ^ 2 * sumSquares x := by
  simp only [sumSquares, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

theorem quadratic_smul (H : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    quadratic H (t • x) = t ^ 2 * quadratic H x := by
  simp only [quadratic, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, pow_two, mul_assoc]

theorem continuous_sumSquares : Continuous (sumSquares (ι := ι)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

theorem continuous_quadratic (H : Matrix ι ι ℝ) : Continuous (quadratic H) := by
  classical
  change Continuous (fun x : ι → ℝ => ∑ i, x i * (Matrix.toLin' H x) i)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp (Matrix.toLin' H).continuous_on_pi)

/-- Uniform second-order approximation at the origin. -/
def QuadraticExpansion (H : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ x : ι → ℝ, (∀ i, |x i| ≤ r) →
    |f x - f 0 + (1 / 2 : ℝ) * quadratic H x| ≤ ε * sumSquares x

/-- The displacement at which the original objective is evaluated. -/
noncomputable def displacement (t : ℝ) (a : ι → ℝ) (k : ι → ℤ) : ι → ℝ :=
  t⁻¹ • latticePoint t a k

omit [Fintype ι] in
theorem displacement_apply (t : ℝ) (a : ι → ℝ) (k : ι → ℤ) (i : ι) :
    displacement t a k i = latticePoint t a k i / t := by
  simp only [displacement, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

omit [Fintype ι] in
theorem tendsto_displacement_floorIndex {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (a : ℕ → ι → ℝ) (x : ι → ℝ) :
    Tendsto (fun n => displacement (t n) (a n) (floorIndex (t n) (a n) x)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp ht).smul (tendsto_quantize_of_tendsto_atTop ht a x)
  simpa only [Function.comp_def, zero_smul, displacement, quantize] using h

private theorem eventually_coordinate_box {z : ℕ → ι → ℝ} (hz : Tendsto z atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ i, |z n i| ≤ r := by
  have hh := Metric.tendsto_nhds.mp hz r hr
  filter_upwards [hh] with n hn
  intro i
  rw [dist_zero_right] at hn
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (z n) i).trans hn.le

private theorem scaled_sumSquares (t : ℝ) (ht : t ≠ 0) (a : ι → ℝ) (k : ι → ℤ) :
    t ^ 2 * sumSquares (displacement t a k) = sumSquares (latticePoint t a k) := by
  rw [displacement, sumSquares_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

private theorem scaled_quadratic (H : Matrix ι ι ℝ) (t : ℝ) (ht : t ≠ 0)
    (a : ι → ℝ) (k : ι → ℤ) :
    t ^ 2 * quadratic H (displacement t a k) = quadratic H (latticePoint t a k) := by
  rw [displacement, quadratic_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

/-- The centered exponent tends to the Gaussian exponent at each rescaled point. -/
theorem tendsto_scaled_exponent {H : Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hExp : QuadraticExpansion H f) {t : ℕ → ℝ} (ht₀ : ∀ n, 0 < t n)
    (ht : Tendsto t atTop atTop) (a : ℕ → ι → ℝ) (x : ι → ℝ) :
    Tendsto (fun n => (t n) ^ 2 *
      (f (displacement (t n) (a n) (floorIndex (t n) (a n) x)) - f 0))
      atTop (𝓝 (-(1 / 2 : ℝ) * quadratic H x)) := by
  let k n := floorIndex (t n) (a n) x
  let y n := quantize (t n) (a n) x
  let z n := displacement (t n) (a n) (k n)
  let R n := (t n) ^ 2 * (f (z n) - f 0 + (1 / 2 : ℝ) * quadratic H (z n))
  have hy : Tendsto y atTop (𝓝 x) := tendsto_quantize_of_tendsto_atTop ht a x
  have hz : Tendsto z atTop (𝓝 0) := tendsto_displacement_floorIndex ht a x
  have hS (n : ℕ) : (t n) ^ 2 * sumSquares (z n) = sumSquares (y n) :=
    scaled_sumSquares _ (ht₀ n).ne' _ _
  have hQ (n : ℕ) : (t n) ^ 2 * quadratic H (z n) = quadratic H (y n) :=
    scaled_quadratic H _ (ht₀ n).ne' _ _
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M := sumSquares x + 1
    have hM : 0 < M := by dsimp [M]; linarith only [sumSquares_nonneg x]
    let δ := ε / (2 * M)
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hM)
    obtain ⟨r, hr, hbox⟩ := hExp δ hδ
    have hbounded : ∀ᶠ n in atTop, sumSquares (y n) < M :=
      (continuous_sumSquares.continuousAt.tendsto.comp hy).eventually_lt_const
        (by dsimp [M]; linarith)
    filter_upwards [eventually_coordinate_box hz hr, hbounded] with n hn hnM
    have hrem := hbox (z n) hn
    rw [Real.dist_eq, sub_zero, show R n = (t n) ^ 2 *
      (f (z n) - f 0 + (1 / 2 : ℝ) * quadratic H (z n)) from rfl, abs_mul,
      abs_of_nonneg (sq_nonneg (t n))]
    calc
      _ ≤ (t n) ^ 2 * (δ * sumSquares (z n)) := mul_le_mul_of_nonneg_left hrem (sq_nonneg _)
      _ = δ * sumSquares (y n) := by rw [← hS n]; ring
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hnM.le hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
      _ < ε := by linarith
  have hscale : (fun n => (t n) ^ 2 * (f (z n) - f 0)) =
      fun n => R n - (1 / 2 : ℝ) * quadratic H (y n) := by
    funext n
    rw [← hQ n]
    unfold R
    ring
  change Tendsto (fun n => (t n) ^ 2 * (f (z n) - f 0)) _ _
  rw [hscale]
  have hqt : Tendsto (fun n => quadratic H (y n)) atTop (𝓝 (quadratic H x)) :=
    (continuous_quadratic H).continuousAt.tendsto.comp hy
  simpa only [zero_sub, neg_mul] using hR.sub (tendsto_const_nhds.mul hqt :
    Tendsto (fun n => (1 / 2 : ℝ) * quadratic H (y n)) atTop
      (𝓝 ((1 / 2 : ℝ) * quadratic H x)))

/-- The lattice rounding preserves a quadratic lower bound up to the mesh error. -/
theorem sumSquares_quantize_lower {t : ℝ} (ht : 0 < t) (a x : ι → ℝ) :
    (1 / 2 : ℝ) * sumSquares x - Fintype.card ι * (1 / t) ^ 2 ≤ sumSquares (quantize t a x) := by
  have hcoord (i : ι) : (1 / 2 : ℝ) * x i ^ 2 - (1 / t) ^ 2 ≤ quantize t a x i ^ 2 := by
    have hsq : (quantize t a x i - x i) ^ 2 ≤ (1 / t) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (div_nonneg zero_le_one ht.le)]
      exact abs_quantize_sub_le ht a x i
    nlinarith only [hsq, sq_nonneg (2 * quantize t a x i - x i)]
  simp only [sumSquares, mul_sum]
  rw [show (Fintype.card ι : ℝ) * (1 / t) ^ 2 = ∑ _i : ι, (1 / t) ^ 2 by
      simp [sum_const, nsmul_eq_mul], ← sum_sub_distrib]
  exact sum_le_sum fun i _ => hcoord i

/-- A coercive quadratic expansion gives a uniform upper bound on a small box. -/
theorem exists_laplaceBox {H : Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hExp : QuadraticExpansion H f) (hcoer : ∀ x, c * sumSquares x ≤ quadratic H x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ι → ℝ, (∀ i, |x i| ≤ r) →
      f x - f 0 ≤ -(c / 4) * sumSquares x := by
  obtain ⟨r, hr, h⟩ := hExp (c / 4) (div_pos hc (by norm_num))
  refine ⟨r, hr, fun x hx => ?_⟩
  have hb := (le_abs_self _).trans (h x hx)
  linarith only [hb, hcoer x]

theorem exp_scaled_le_gaussian {f : (ι → ℝ) → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t)
    (a x : ι → ℝ)
    (hLocal : f (displacement t a (floorIndex t a x)) - f 0 ≤
      -c * sumSquares (displacement t a (floorIndex t a x))) :
    Real.exp (t ^ 2 * (f (displacement t a (floorIndex t a x)) - f 0)) ≤
      Real.exp (c * Fintype.card ι) * Real.exp (-(c / 2) * sumSquares x) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hmesh : (1 / t) ^ 2 ≤ 1 := by
    have hdiv : 1 / t ≤ (1 : ℝ) := (div_le_iff₀ ht₀).2 (by simpa only [one_mul] using ht)
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg zero_le_one ht₀.le) hdiv 2
  have hlower : (1 / 2 : ℝ) * sumSquares x - Fintype.card ι ≤ sumSquares (quantize t a x) := by
    have hdim := mul_le_mul_of_nonneg_left hmesh (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith only [hdim, sumSquares_quantize_lower ht₀ a x]
  have hQ : t ^ 2 * (f (displacement t a (floorIndex t a x)) - f 0) ≤
      -c * sumSquares (quantize t a x) := by
    calc
      _ ≤ t ^ 2 * (-c * sumSquares (displacement t a (floorIndex t a x))) :=
        mul_le_mul_of_nonneg_left hLocal (sq_nonneg t)
      _ = _ := by
        change _ = -c * sumSquares (latticePoint t a (floorIndex t a x))
        rw [← scaled_sumSquares t ht₀.ne']
        ring
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hQ, mul_le_mul_of_nonneg_left hlower hc.le]

variable [DecidableEq ι]

/-- Integer labels whose original displacements lie within a fixed coordinate box. -/
noncomputable def latticeBox (t : ℝ) (a : ι → ℝ) (r : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc ⌈a i - r * t ^ 2⌉ ⌊a i + r * t ^ 2⌋

theorem mem_latticeBox {t : ℝ} (ht : 0 < t) (a : ι → ℝ) (r : ℝ) (k : ι → ℤ) :
    k ∈ latticeBox t a r ↔ ∀ i, |displacement t a k i| ≤ r := by
  rw [latticeBox, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, displacement_apply, latticePoint, abs_le,
    le_div_iff₀ ht, div_le_iff₀ ht, le_div_iff₀ ht, div_le_iff₀ ht]
  constructor <;> intro h <;> constructor <;> nlinarith only [h.1, h.2]

/-- The Laplace limit under eventual coverage of the rescaled points and
a uniform quadratic upper bound wherever a weight is retained. -/
theorem tendsto_laplace_sum {H : Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hH : H.PosDef) (hExp : QuadraticExpansion H f)
    {t : ℕ → ℝ} (ht₀ : ∀ n, 0 < t n) (ht : Tendsto t atTop atTop)
    (a : ℕ → ι → ℝ) (s : ℕ → Finset (ι → ℤ)) (A : ℕ → (ι → ℤ) → ℝ)
    {c C A₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hLocal : ∀ᶠ n in atTop, ∀ k ∈ s n,
      f (displacement (t n) (a n) k) - f 0 ≤ -c * sumSquares (displacement (t n) (a n) k))
    (hCover : ∀ x : ι → ℝ, ∀ᶠ n in atTop, floorIndex (t n) (a n) x ∈ s n)
    (hAmpBound : ∀ᶠ n in atTop, ∀ k ∈ s n, |A n k| ≤ C)
    (hAmpLimit : ∀ x : ι → ℝ, Tendsto (fun n => A n (floorIndex (t n) (a n) x)) atTop (𝓝 A₀)) :
    Tendsto (fun n => (1 / t n) ^ Fintype.card ι * ∑ k ∈ s n,
      A n k * Real.exp ((t n) ^ 2 * (f (displacement (t n) (a n) k) - f 0)))
      atTop (𝓝 (A₀ * ((Real.sqrt (2 * Real.pi)) ^ Fintype.card ι / Real.sqrt H.det))) := by
  let w (n : ℕ) (k : ι → ℤ) :=
    if k ∈ s n then A n k * Real.exp ((t n) ^ 2 * (f (displacement (t n) (a n) k) - f 0)) else 0
  let b (x : ι → ℝ) := (C * Real.exp (c * Fintype.card ι)) * Real.exp (-(c / 2) * sumSquares x)
  have hZero (n : ℕ) (k : ι → ℤ) (hk : k ∉ s n) : w n k = 0 := if_neg hk
  have hB : Integrable b :=
    (integrable_productGaussian (κ := ι) (div_pos hc (by norm_num))).const_mul _
  have hDominated : ∀ᶠ n in atTop, ∀ᵐ x, ‖w n (floorIndex (t n) (a n) x)‖ ≤ b x := by
    filter_upwards [ht.eventually_ge_atTop 1, hLocal, hAmpBound] with n hn hLocalN hAmpN
    refine ae_of_all _ fun x => ?_
    by_cases hk : floorIndex (t n) (a n) x ∈ s n
    · rw [Real.norm_eq_abs]
      simp only [w, if_pos hk, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ C * Real.exp ((t n) ^ 2 * (f (displacement (t n) (a n) (floorIndex (t n) (a n) x)) - f 0)) :=
          mul_le_mul_of_nonneg_right (hAmpN _ hk) (Real.exp_pos _).le
        _ ≤ C * (Real.exp (c * Fintype.card ι) * Real.exp (-(c / 2) * sumSquares x)) :=
          mul_le_mul_of_nonneg_left (exp_scaled_le_gaussian hc hn _ _ (hLocalN _ hk)) hC
        _ = _ := by unfold b; ring
    · rw [hZero n _ hk, norm_zero]
      unfold b
      positivity
  have hPoint (x : ι → ℝ) :
      Tendsto (fun n => w n (floorIndex (t n) (a n) x)) atTop (𝓝 (A₀ * matrixGaussian H x)) := by
    have h := (hAmpLimit x).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_scaled_exponent hExp ht₀ ht a x))
    apply h.congr'
    filter_upwards [hCover x] with n hn
    simp only [Function.comp_def, w, if_pos hn]
  have hLimit := tendsto_integral_filter_of_dominated_convergence
    (F := fun n x => w n (floorIndex (t n) (a n) x)) b
    (Eventually.of_forall fun n => (integrable_floorStep (ht₀ n) (a n) (s n) (w n) (hZero n)).aestronglyMeasurable)
    hDominated hB (ae_of_all _ hPoint)
  have hSum (n : ℕ) : (∑ k ∈ s n, w n k) =
      ∑ k ∈ s n, A n k * Real.exp ((t n) ^ 2 * (f (displacement (t n) (a n) k) - f 0)) :=
    sum_congr rfl fun k hk => if_pos hk
  simpa only [integral_floorStep (ht₀ _) (a _) (s _) (w _) (hZero _), hSum,
    integral_const_mul, integral_matrixGaussian hH] using hLimit

omit [DecidableEq ι] in
/-- A fixed box in the original coordinates contains each given rescaled
point eventually. -/
theorem eventually_floorIndex_mem_of_box {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (a : ℕ → ι → ℝ) (s : ℕ → Finset (ι → ℤ)) {r : ℝ} (hr : 0 < r)
    (hs : ∀ n k, k ∈ s n ↔ ∀ i, |displacement (t n) (a n) k i| ≤ r) (x : ι → ℝ) :
    ∀ᶠ n in atTop, floorIndex (t n) (a n) x ∈ s n :=
  (eventually_coordinate_box (tendsto_displacement_floorIndex ht a x) hr).mono
    (fun n hn => (hs n _).2 hn)

/-- The Laplace limit restricted to a sufficiently small fixed coordinate box. -/
theorem tendsto_laplace_sum_of_box {H : Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hH : H.PosDef) (hExp : QuadraticExpansion H f)
    {t : ℕ → ℝ} (ht₀ : ∀ n, 0 < t n) (ht : Tendsto t atTop atTop)
    (a : ℕ → ι → ℝ) (s : ℕ → Finset (ι → ℤ)) (A : ℕ → (ι → ℤ) → ℝ)
    {r c C A₀ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C)
    (hs : ∀ n k, k ∈ s n ↔ ∀ i, |displacement (t n) (a n) k i| ≤ r)
    (hLocal : ∀ y : ι → ℝ, (∀ i, |y i| ≤ r) → f y - f 0 ≤ -c * sumSquares y)
    (hAmpBound : ∀ᶠ n in atTop, ∀ k ∈ s n, |A n k| ≤ C)
    (hAmpLimit : ∀ x : ι → ℝ, Tendsto (fun n => A n (floorIndex (t n) (a n) x)) atTop (𝓝 A₀)) :
    Tendsto (fun n => (1 / t n) ^ Fintype.card ι * ∑ k ∈ s n,
      A n k * Real.exp ((t n) ^ 2 * (f (displacement (t n) (a n) k) - f 0)))
      atTop (𝓝 (A₀ * ((Real.sqrt (2 * Real.pi)) ^ Fintype.card ι / Real.sqrt H.det))) :=
  tendsto_laplace_sum hH hExp ht₀ ht a s A hc hC
    (Eventually.of_forall fun n k hk => hLocal _ ((hs n k).1 hk))
    (eventually_floorIndex_mem_of_box ht a s hr hs) hAmpBound hAmpLimit

end QEDE060.DiscreteLaplace
