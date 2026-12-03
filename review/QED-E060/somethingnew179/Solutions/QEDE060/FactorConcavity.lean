import Solutions.QEDE060.ConcavityCertificate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Concavity from the covariance matrix

The second derivative along a line in the positive orthant is a nonpositive
multiple of the covariance quadratic form.
-/

namespace QEDE060

open Finset Set

abbrev FactorCoordinates := Fin 4 → ℝ

private abbrev Spectrum := SpectrumData.Spectrum

def factorPositiveOrthant : Set FactorCoordinates := {x | ∀ i, 0 < x i}

private theorem factorPositiveOrthant_convex : Convex ℝ factorPositiveOrthant := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  have hx' : 0 < x i := hx i
  have hy' : 0 < y i := hy i
  rcases ha.eq_or_lt with he | hp
  · have hb' : 0 < b := by linarith
    rw [← he, zero_mul, zero_add]
    exact mul_pos hb' hy'
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx') (mul_nonneg hb hy'.le)

private def line (a d : FactorCoordinates) (t : ℝ) : FactorCoordinates :=
  fun i => a i + d i * t

private def lineDomain (a d : FactorCoordinates) : Set ℝ :=
  {t | line a d t ∈ factorPositiveOrthant}

private theorem lineDomain_convex (a d : FactorCoordinates) : Convex ℝ (lineDomain a d) := by
  intro t ht u hu r s hr hs hrs
  have h := factorPositiveOrthant_convex ht hu hr hs hrs
  have he : line a d (r * t + s * u) = r • line a d t + s • line a d u := by
    funext i
    simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (r + s) * a i + d i * (r * t + s * u) := by rw [hrs, one_mul]
      _ = _ := by ring
  change line a d (r * t + s * u) ∈ factorPositiveOrthant
  rw [he]
  exact h

private theorem line_hasDerivAt (a d : FactorCoordinates) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun t => line a d t i) (d i) t := by
  exact (hasDerivAt_const_mul (d i) (x := t)).const_add (a i)

private noncomputable def ratio (a d : FactorCoordinates) (i : Fin 4) (t : ℝ) : ℝ :=
  d i / line a d t i

private theorem ratio_hasDerivAt (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d)
    (i : Fin 4) : HasDerivAt (ratio a d i) (-(ratio a d i t) ^ 2) t := by
  have hz : 0 < line a d t i := ht i
  have h := (hasDerivAt_const t (d i)).div (line_hasDerivAt a d i t) hz.ne'
  have he : -(ratio a d i t) ^ 2 = (0 * line a d t i - d i * d i) / (line a d t i) ^ 2 := by
    rw [ratio, div_pow]
    ring
  rw [he]
  exact h

private noncomputable def coordinates (a d : FactorCoordinates) (t : ℝ) : FactorCoordinates :=
  fun i => Real.sqrt (line a d t i)

private theorem coordinates_pos (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    ∀ i, 0 < coordinates a d t i :=
  fun i => Real.sqrt_pos.2 (ht i)

private theorem sum_coord_of_mem (s : Spectrum) (hs : s ∈ SpectrumData.spectra) :
    ∑ i, SpectrumData.coord i s = 5 := by
  have hall : SpectrumData.spectra.all (fun s => decide (∑ i, SpectrumData.coord i s = 5)) =
      true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall s hs)

private theorem hasDerivWithinAt_listSum {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (f' : α → ℝ) {D : Set ℝ} {t : ℝ}
    (h : ∀ s ∈ xs, HasDerivWithinAt (f s) (f' s) D t) :
    HasDerivWithinAt (fun r => (xs.map (fun s => f s r)).sum) (xs.map f').sum D t := by
  induction xs with
  | nil => simpa only [List.map_nil, List.sum_nil] using (hasDerivWithinAt_const t D (0 : ℝ))
  | cons s xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h s (by simp)).add (ih fun u hu => h u (by simp [hu]))

private noncomputable def expMonomial (a d : FactorCoordinates) (s : Spectrum) (t : ℝ) : ℝ :=
  Real.exp (∑ i, (SpectrumData.coord i s : ℝ) *
    (Real.log (line a d t i) / 2))

private theorem expMonomial_hasDerivAt (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d)
    (s : Spectrum) : HasDerivAt (expMonomial a d s)
      ((expMonomial a d s t) * (∑ i, (SpectrumData.coord i s : ℝ) * ratio a d i t) / 2) t := by
  have ht' (i : Fin 4) : 0 < line a d t i := ht i
  have hterm (i : Fin 4) : HasDerivAt (fun r => (SpectrumData.coord i s : ℝ) *
      (Real.log (line a d r i) / 2))
      ((SpectrumData.coord i s : ℝ) * ratio a d i t / 2) t := by
    rw [mul_div_assoc]
    exact (((line_hasDerivAt a d i t).log (ht' i).ne').div_const 2).const_mul
      (SpectrumData.coord i s : ℝ)
  have hs := (HasDerivAt.fun_sum (u := (univ : Finset (Fin 4))) (fun i _ => hterm i)).exp
  have he : expMonomial a d s t * (∑ i, (SpectrumData.coord i s : ℝ) * ratio a d i t) / 2 =
      expMonomial a d s t * ∑ i, (SpectrumData.coord i s : ℝ) * ratio a d i t / 2 := by
    rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
    congr 1
  rw [he]
  exact hs

private lemma list_weighted_sum (l : List Spectrum) (W : Spectrum → ℝ) (u : FactorCoordinates) :
    (l.map (fun s => W s * (∑ i, (SpectrumData.coord i s : ℝ) * u i))).sum =
      ∑ i, (l.map (fun s => W s * SpectrumData.coord i s)).sum * u i := by
  induction l with
  | nil => simp
  | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]
      rw [mul_sum]
      simp only [mul_assoc]

private theorem expMonomial_eq (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d)
    (s : Spectrum) : expMonomial a d s t = SpectrumData.realMonomial (coordinates a d t) s := by
  have h (i : Fin 4) : 0 < line a d t i := ht i
  have hterm (i : Fin 4) :
      Real.exp ((SpectrumData.coord i s : ℝ) * (Real.log (line a d t i) / 2)) =
        coordinates a d t i ^ SpectrumData.coord i s := by
    rw [← Real.log_sqrt (h i).le, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.2 (h i))]
    rfl
  simp only [expMonomial, Real.exp_sum, hterm, Fin.prod_univ_four,
    SpectrumData.realMonomial]
  rfl

private theorem list_map_div {α : Type*} (l : List α) (W : α → ℝ) (b : ℝ) :
    (l.map (fun s => W s / b)).sum = (l.map W).sum / b := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

private theorem evaluateAlong_hasDeriv (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d)
    (coef : Spectrum → ℕ) :
    HasDerivWithinAt (fun v => SpectrumData.evaluateReal (coordinates a d v) coef)
      ((∑ i, SpectrumData.evaluateReal (coordinates a d t) (fun s => coef s * SpectrumData.coord i s) *
        ratio a d i t) / 2) (lineDomain a d) t := by
  let l := SpectrumData.spectra
  let W (s : Spectrum) : ℝ := (SpectrumData.weight s : ℝ) * (coef s : ℝ)
  let Wt (s : Spectrum) : ℝ := W s * SpectrumData.realMonomial (coordinates a d t) s
  let score (s : Spectrum) : ℝ := ∑ i, (SpectrumData.coord i s : ℝ) * ratio a d i t
  have hlocal (s : Spectrum) : HasDerivWithinAt (fun v => W s * expMonomial a d s v)
      (Wt s * score s / 2) (lineDomain a d) t := by
    have h := ((expMonomial_hasDerivAt a d ht s).const_mul (W s)).hasDerivWithinAt
      (s := lineDomain a d)
    rw [show W s * (expMonomial a d s t * score s / 2) = Wt s * score s / 2 by
      rw [expMonomial_eq a d ht]; dsimp only [Wt]; ring] at h
    exact h
  have hs := hasDerivWithinAt_listSum l (fun s v => W s * expMonomial a d s v)
    (fun s => Wt s * score s / 2) (fun s _ => hlocal s)
  have hd :
      (l.map (fun s => Wt s * score s / 2)).sum =
        (∑ i, SpectrumData.evaluateReal (coordinates a d t)
          (fun s => coef s * SpectrumData.coord i s) * ratio a d i t) / 2 := by
    rw [list_map_div]
    dsimp only [score]
    rw [list_weighted_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    unfold SpectrumData.evaluateReal
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [Wt, W, Nat.cast_mul]
    ring
  rw [← hd]
  have he (v : ℝ) (hv : v ∈ lineDomain a d) :
      SpectrumData.evaluateReal (coordinates a d v) coef =
        (l.map (fun s => W s * expMonomial a d s v)).sum := by
    unfold SpectrumData.evaluateReal
    simp only [l, W, expMonomial_eq a d hv]
  exact hs.congr he (he t ht)

private theorem evaluateReal_pos (x : FactorCoordinates) (hx : x ∈ factorPositiveOrthant)
    (coef : Spectrum → ℕ) (s : Spectrum) (hs : s ∈ SpectrumData.spectra)
    (hw : 0 < SpectrumData.weight s) (hc : 0 < coef s) :
    0 < SpectrumData.evaluateReal x coef := by
  let term (u : Spectrum) := (SpectrumData.weight u : ℝ) * (coef u : ℝ) *
    SpectrumData.realMonomial x u
  have hx' (i : Fin 4) : 0 < x i := hx i
  have ht (u : Spectrum) : 0 < SpectrumData.realMonomial x u := by
    unfold SpectrumData.realMonomial
    exact mul_pos (mul_pos (mul_pos (pow_pos (hx' 0) _) (pow_pos (hx' 1) _))
      (pow_pos (hx' 2) _)) (pow_pos (hx' 3) _)
  have hp : 0 < term s := mul_pos
    (mul_pos (by exact_mod_cast hw) (by exact_mod_cast hc)) (ht s)
  have hnon (u : ℝ) (hu : u ∈ SpectrumData.spectra.map term) : 0 ≤ u := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    exact mul_nonneg (by positivity) (ht v).le
  exact hp.trans_le (List.single_le_sum hnon _ (List.mem_map_of_mem hs))

theorem factorPartition_pos (x : FactorCoordinates) (hx : x ∈ factorPositiveOrthant) :
    0 < partition x := by
  rw [partition_eq_evaluateReal]
  exact evaluateReal_pos x hx (fun _ => 1) (2, 1, 1, 1) (by decide) (by decide) (by decide)

theorem factorFirstMoment_pos (x : FactorCoordinates) (hx : x ∈ factorPositiveOrthant)
    (i : Fin 4) : 0 < firstMoment x i := by
  rw [firstMoment_eq_evaluateReal]
  have h : ∀ i, 0 < SpectrumData.coord i (2, 1, 1, 1) := by decide
  exact evaluateReal_pos x hx (SpectrumData.coord i) (2, 1, 1, 1) (by decide) (by decide) (h i)

private theorem evaluateReal_sum_coord (x : FactorCoordinates) (coef : Spectrum → ℕ) :
    (∑ i, SpectrumData.evaluateReal x (fun s => coef s * SpectrumData.coord i s)) =
      5 * SpectrumData.evaluateReal x coef := by
  let l := SpectrumData.spectra
  let W (s : Spectrum) : ℝ :=
    (SpectrumData.weight s : ℝ) * (coef s : ℝ) * SpectrumData.realMonomial x s
  have hEval (i : Fin 4) :
      SpectrumData.evaluateReal x (fun s => coef s * SpectrumData.coord i s) =
        (l.map (fun s => W s * SpectrumData.coord i s)).sum := by
    unfold SpectrumData.evaluateReal
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [W, Nat.cast_mul]
    ring
  simp_rw [hEval]
  have h := list_weighted_sum l W (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  change (l.map fun s => W s * ∑ i, (SpectrumData.coord i s : ℝ)).sum = 5 * (l.map W).sum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have hc : (∑ i, (SpectrumData.coord i s : ℝ)) = 5 := by
    exact_mod_cast sum_coord_of_mem s hs
  rw [hc, mul_comm]

theorem firstMoment_sum (x : FactorCoordinates) : (∑ i, firstMoment x i) = 5 * partition x := by
  simpa only [firstMoment_eq_evaluateReal, partition_eq_evaluateReal, one_mul] using
    evaluateReal_sum_coord x (fun _ => 1)

private theorem secondMoment_sum (x : FactorCoordinates) (i : Fin 4) :
    (∑ j, secondMoment x i j) = 5 * firstMoment x i := by
  simpa only [firstMoment_eq_evaluateReal, secondMoment_eq_evaluateReal] using
    evaluateReal_sum_coord x (SpectrumData.coord i)

private theorem covariance_row_sum (x : FactorCoordinates) (i : Fin 4) :
    (∑ j, covarianceEntry x i j) = 0 := by
  simp only [covarianceEntry, sum_add_distrib, sum_sub_distrib]
  have hdiag : (∑ j : Fin 4, (if i = j then 10 else 0) * partition x * firstMoment x i) =
      10 * partition x * firstMoment x i := by
    simp
  rw [hdiag, ← mul_sum, ← mul_sum, secondMoment_sum, firstMoment_sum]
  ring

private noncomputable def covarianceQuadratic (x u : FactorCoordinates) : ℝ :=
  ∑ i, ∑ j, covarianceEntry x i j * u i * u j

private theorem covariance_shift (x u : FactorCoordinates) (a : ℝ) :
    covarianceQuadratic x (fun i => u i - a) = covarianceQuadratic x u := by
  have hr (i : Fin 4) : (∑ j, covarianceEntry x i j * (u j - a)) =
      ∑ j, covarianceEntry x i j * u j := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, covariance_row_sum, zero_mul, sub_zero]
  have hcol (j : Fin 4) : (∑ i, covarianceEntry x i j) = 0 := by
    simpa only [covarianceEntry_symm x j] using covariance_row_sum x j
  have hc (j : Fin 4) : (∑ i, covarianceEntry x i j * (u i - a)) =
      ∑ i, covarianceEntry x i j * u i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  unfold covarianceQuadratic
  calc
    _ = ∑ i, (∑ j, covarianceEntry x i j * (u j - a)) * (u i - a) := by
      simp_rw [sum_mul]
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (∑ i, covarianceEntry x i j * (u i - a)) * u j := by
      simp_rw [hr, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp_rw [hc, sum_mul]
      rw [sum_comm]

private theorem covarianceQuadratic_nonneg (checks : covarianceCertificateChecks = true)
    (x u : FactorCoordinates) (hx : x ∈ factorPositiveOrthant) :
    0 ≤ covarianceQuadratic x u := by
  let v : FactorCoordinates := fun i => u i - u 3
  have hv : v 3 = 0 := sub_self _
  have he : covarianceQuadratic x v =
      covarianceEntry x 0 0 * v 0 ^ 2 + 2 * covarianceEntry x 0 1 * v 0 * v 1 +
      2 * covarianceEntry x 0 2 * v 0 * v 2 + covarianceEntry x 1 1 * v 1 ^ 2 +
      2 * covarianceEntry x 1 2 * v 1 * v 2 + covarianceEntry x 2 2 * v 2 ^ 2 := by
    simp only [covarianceQuadratic, Fin.sum_univ_four, hv, mul_zero, zero_mul, add_zero,
      covarianceEntry_symm x 1 0, covarianceEntry_symm x 2 0, covarianceEntry_symm x 2 1]
    ring
  rw [← covariance_shift x u (u 3)]
  change 0 ≤ covarianceQuadratic x v
  rw [he]
  by_cases hn : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0
  · exact (covariance_quadratic_pos_of_certificate checks x hx _ _ _ hn).le
  · push Not at hn
    simp [hn.1, hn.2.1, hn.2.2]

private noncomputable def linePartition (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  partition (coordinates a d t)

private noncomputable def lineFirst (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  (∑ i, firstMoment (coordinates a d t) i * ratio a d i t) / 2

private noncomputable def lineSecond (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  (∑ i, (((∑ j, secondMoment (coordinates a d t) i j * ratio a d j t) / 2) *
    ratio a d i t - firstMoment (coordinates a d t) i * (ratio a d i t) ^ 2)) / 2

private theorem linePartition_hasDeriv (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    HasDerivWithinAt (linePartition a d) (lineFirst a d t) (lineDomain a d) t := by
  change HasDerivWithinAt (fun v => partition (coordinates a d v)) (lineFirst a d t)
    (lineDomain a d) t
  simpa only [lineFirst, partition_eq_evaluateReal, firstMoment_eq_evaluateReal,
    one_mul] using evaluateAlong_hasDeriv a d ht (fun _ => 1)

private theorem lineFirst_hasDeriv (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    HasDerivWithinAt (lineFirst a d) (lineSecond a d t) (lineDomain a d) t := by
  have hm (i : Fin 4) : HasDerivWithinAt (fun v => firstMoment (coordinates a d v) i)
      ((∑ j, secondMoment (coordinates a d t) i j * ratio a d j t) / 2) (lineDomain a d) t := by
    simpa only [firstMoment_eq_evaluateReal, secondMoment_eq_evaluateReal] using
      evaluateAlong_hasDeriv a d ht (SpectrumData.coord i)
  have hs := (HasDerivWithinAt.fun_sum (u := (univ : Finset (Fin 4)))
    (fun i _ => (hm i).mul (ratio_hasDerivAt a d ht i).hasDerivWithinAt)).div_const 2
  change HasDerivWithinAt
    (fun v => (∑ i, firstMoment (coordinates a d v) i * ratio a d i v) / 2)
    (lineSecond a d t) (lineDomain a d) t
  simpa only [lineSecond, mul_neg, sub_eq_add_neg, Pi.mul_apply] using hs

private theorem covarianceQuadratic_formula (x u : FactorCoordinates) :
    covarianceQuadratic x u =
      10 * partition x * (∑ i, firstMoment x i * u i ^ 2) -
        5 * partition x * (∑ i, ∑ j, secondMoment x i j * u i * u j) +
        3 * (∑ i, firstMoment x i * u i) ^ 2 := by
  simp [covarianceQuadratic, covarianceEntry, Fin.sum_univ_four]
  ring

private theorem lineSecond_formula (a d : FactorCoordinates) (t : ℝ) :
    lineSecond a d t =
      (∑ i, ∑ j, secondMoment (coordinates a d t) i j * ratio a d i t * ratio a d j t) / 4 -
        (∑ i, firstMoment (coordinates a d t) i * (ratio a d i t) ^ 2) / 2 := by
  simp only [lineSecond, Fin.sum_univ_four]
  ring

/-- The power of the partition polynomial whose concavity gives the tangent. -/
noncomputable def squareRootPartition (z : FactorCoordinates) : ℝ :=
  partition (fun i => Real.sqrt (z i)) ^ (2 / 5 : ℝ)

private noncomputable def curve (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  squareRootPartition (line a d t)

private noncomputable def curveSlope (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  lineFirst a d t * (2 / 5 : ℝ) * linePartition a d t ^ (2 / 5 - 1 : ℝ)

private noncomputable def curveCurvature (a d : FactorCoordinates) (t : ℝ) : ℝ :=
  -(linePartition a d t ^ (2 / 5 - 2 : ℝ)) / 50 *
    covarianceQuadratic (coordinates a d t) (fun i => ratio a d i t)

private theorem curve_hasDeriv (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    HasDerivWithinAt (curve a d) (curveSlope a d t) (lineDomain a d) t :=
  (linePartition_hasDeriv a d ht).rpow_const (Or.inl (factorPartition_pos _
    (coordinates_pos a d ht)).ne')

private theorem curveSlope_hasDeriv (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    HasDerivWithinAt (curveSlope a d) (curveCurvature a d t) (lineDomain a d) t := by
  have hp : 0 < linePartition a d t := factorPartition_pos _ (coordinates_pos a d ht)
  have h₁ := ((lineFirst_hasDeriv a d ht).mul_const (2 / 5 : ℝ)).mul
    ((linePartition_hasDeriv a d ht).rpow_const (p := (2 / 5 - 1 : ℝ)) (Or.inl hp.ne'))
  have hpow : linePartition a d t ^ (2 / 5 - 1 : ℝ) =
      linePartition a d t ^ (2 / 5 - 2 : ℝ) * linePartition a d t := by
    rw [show (2 / 5 - 1 : ℝ) = (2 / 5 - 2 : ℝ) + 1 by ring, Real.rpow_add hp, Real.rpow_one]
  have he : lineSecond a d t * (2 / 5 : ℝ) * linePartition a d t ^ (2 / 5 - 1 : ℝ) +
      lineFirst a d t * (2 / 5 : ℝ) *
        (lineFirst a d t * (2 / 5 - 1 : ℝ) * linePartition a d t ^ (2 / 5 - 1 - 1 : ℝ)) =
      curveCurvature a d t := by
    unfold curveCurvature
    rw [hpow, show (2 / 5 - 1 - 1 : ℝ) = 2 / 5 - 2 by ring, covarianceQuadratic_formula,
      lineSecond_formula]
    unfold lineFirst linePartition
    ring
  rw [← he]
  exact h₁

private theorem curveCurvature_nonpos (checks : covarianceCertificateChecks = true)
    (a d : FactorCoordinates) {t : ℝ} (ht : t ∈ lineDomain a d) :
    curveCurvature a d t ≤ 0 := by
  have hpos := coordinates_pos a d ht
  unfold curveCurvature
  apply mul_nonpos_of_nonpos_of_nonneg
  · have hpower : 0 ≤ linePartition a d t ^ (2 / 5 - 2 : ℝ) :=
      Real.rpow_nonneg (factorPartition_pos _ hpos).le _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpower) (by norm_num)
  · exact covarianceQuadratic_nonneg checks _ _ hpos

private theorem curve_concaveOn (checks : covarianceCertificateChecks = true)
    (a d : FactorCoordinates) :
    ConcaveOn ℝ (lineDomain a d) (curve a d) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := curveSlope a d)
    (f'' := curveCurvature a d) (lineDomain_convex a d)
  · intro t ht
    exact (curve_hasDeriv a d ht).continuousWithinAt
  · intro t ht
    exact (curve_hasDeriv a d (interior_subset ht)).mono interior_subset
  · intro t ht
    exact (curveSlope_hasDeriv a d (interior_subset ht)).mono interior_subset
  · intro t ht
    exact curveCurvature_nonpos checks a d (interior_subset ht)

theorem squareRootPartition_concaveOn (checks : covarianceCertificateChecks = true) :
    ConcaveOn ℝ factorPositiveOrthant squareRootPartition := by
  refine ⟨factorPositiveOrthant_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  let d : FactorCoordinates := fun i => y i - x i
  have h₀ : line x d 0 = x := by ext i; simp [line]
  have h₁ : line x d 1 = y := by ext i; simp [line, d]
  have h₀' : 0 ∈ lineDomain x d := by
    change line x d 0 ∈ factorPositiveOrthant
    rw [h₀]
    exact hx
  have h₁' : 1 ∈ lineDomain x d := by
    change line x d 1 ∈ factorPositiveOrthant
    rw [h₁]
    exact hy
  have h := (curve_concaveOn checks x d).2 h₀' h₁' ha hb hab
  change a * curve x d 0 + b * curve x d 1 ≤ curve x d (a * 0 + b * 1) at h
  simp only [mul_zero, mul_one, zero_add, curve, h₀, h₁] at h
  have he : line x d b = a • x + b • y := by
    ext i
    simp only [line, d, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    nlinarith only [congrArg (fun r : ℝ => r * x i) hab]
  rwa [he] at h

private theorem curve_le_tangent (checks : covarianceCertificateChecks = true)
    (a d : FactorCoordinates) (h₀ : 0 ∈ lineDomain a d) (h₁ : 1 ∈ lineDomain a d) :
    curve a d 1 ≤ curve a d 0 + curveSlope a d 0 := by
  have hseg : Icc (0 : ℝ) 1 ⊆ lineDomain a d := by
    intro t ht
    have h := lineDomain_convex a d h₀ h₁ (sub_nonneg.mpr ht.2) ht.1
      (show 1 - t + t = 1 by linarith)
    change (1 - t) * 0 + t * 1 ∈ lineDomain a d at h
    simpa only [mul_zero, mul_one, zero_add] using h
  have hcont : ContinuousOn (curve a d) (Icc 0 1) :=
    fun _ ht => (curve_hasDeriv a d (hseg ht)).continuousWithinAt.mono hseg
  have hopen : Ioo (0 : ℝ) 1 ⊆ lineDomain a d := Ioo_subset_Icc_self.trans hseg
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (curve a d) (curveSlope a d t) t :=
    fun _ ht => ((curve_hasDeriv a d (hopen ht)).mono hopen).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (curve a d) (curveSlope a d)
    zero_lt_one hcont hderiv
  have ha : AntitoneOn (curveSlope a d) (lineDomain a d) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (lineDomain_convex a d)
      (fun _ hx => (curveSlope_hasDeriv a d hx).continuousWithinAt)
      (fun _ hx => (curveSlope_hasDeriv a d (interior_subset hx)).mono interior_subset)
      (fun _ hx => curveCurvature_nonpos checks a d (interior_subset hx))
  have hc := ha h₀ (hopen ht) ht.1.le
  rw [he, sub_zero, div_one] at hc
  linarith only [hc]

private theorem partition_power_tangent (checks : covarianceCertificateChecks = true)
    (x y : FactorCoordinates) (hx : x ∈ factorPositiveOrthant) (hy : y ∈ factorPositiveOrthant) :
    partition y ^ (2 / 5 : ℝ) ≤ partition x ^ (2 / 5 : ℝ) *
      (∑ i, (firstMoment x i / (5 * partition x)) * (y i / x i) ^ 2) := by
  let a : FactorCoordinates := fun i => x i ^ 2
  let d : FactorCoordinates := fun i => y i ^ 2 - x i ^ 2
  have hx' (i : Fin 4) : 0 < x i := hx i
  have hy' (i : Fin 4) : 0 < y i := hy i
  have ha0 (i : Fin 4) : line a d 0 i = x i ^ 2 := by simp [line, a]
  have ha1 (i : Fin 4) : line a d 1 i = y i ^ 2 := by simp [line, a, d]
  have h₀ : 0 ∈ lineDomain a d := fun i => by rw [ha0]; exact pow_pos (hx' i) _
  have h₁ : 1 ∈ lineDomain a d := fun i => by rw [ha1]; exact pow_pos (hy' i) _
  have hroot0 : coordinates a d 0 = x := by
    ext i
    rw [coordinates, ha0, Real.sqrt_sq_eq_abs, abs_of_pos (hx' i)]
  have hroot1 : coordinates a d 1 = y := by
    ext i
    rw [coordinates, ha1, Real.sqrt_sq_eq_abs, abs_of_pos (hy' i)]
  have hr (i : Fin 4) : ratio a d i 0 = (y i / x i) ^ 2 - 1 := by
    rw [ratio, ha0, div_pow]
    unfold d
    rw [sub_div, div_self (pow_ne_zero _ (hx' i).ne')]
  have hp := factorPartition_pos x hx
  have hsum :
      (∑ i, firstMoment x i * ((y i / x i) ^ 2 - 1)) =
        (∑ i, firstMoment x i * (y i / x i) ^ 2) - 5 * partition x := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, firstMoment_sum]
  have hsum' :
      (∑ i, (firstMoment x i / (5 * partition x)) * (y i / x i) ^ 2) =
        (∑ i, firstMoment x i * (y i / x i) ^ 2) / (5 * partition x) := by
    simp only [div_eq_mul_inv]
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have ht := curve_le_tangent checks a d h₀ h₁
  change linePartition a d 1 ^ (2 / 5 : ℝ) ≤
    linePartition a d 0 ^ (2 / 5 : ℝ) + curveSlope a d 0 at ht
  simp only [curveSlope, lineFirst, linePartition, hroot0, hroot1, hr, hsum] at ht
  rw [Real.rpow_sub hp, Real.rpow_one] at ht
  refine ht.trans_eq ?_
  rw [hsum']
  field_simp [hp.ne']
  ring

/-- The pointwise partition bound obtained from the covariance certificate. -/
theorem partition_tangent_bound (checks : covarianceCertificateChecks = true)
    (x y : FactorCoordinates) (hx : x ∈ factorPositiveOrthant) (hy : y ∈ factorPositiveOrthant) :
    partition y ≤ partition x *
      (∑ i, (firstMoment x i / (5 * partition x)) * (y i / x i) ^ 2) ^ (5 / 2 : ℝ) := by
  have hp := factorPartition_pos x hx
  have hq := factorPartition_pos y hy
  have hsum : 0 ≤ (∑ i, (firstMoment x i / (5 * partition x)) * (y i / x i) ^ 2) :=
    sum_nonneg fun i _ => mul_nonneg
      (div_nonneg (factorFirstMoment_pos x hx i).le (by positivity)) (sq_nonneg _)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _)
    (partition_power_tangent checks x y hx hy) (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  rw [← Real.rpow_mul hq.le, Real.mul_rpow (Real.rpow_nonneg hp.le _) hsum,
    ← Real.rpow_mul hp.le, show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one] at h
  exact h

end QEDE060
