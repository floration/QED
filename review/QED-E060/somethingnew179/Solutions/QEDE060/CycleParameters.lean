import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cycle parameters for the 5-regular model

This is the scalar series in equations (2.2) and (2.3) of Díaz et al.
The indexing of the series starts at cycles of length one.
-/

namespace OpenProblems.QEDE060

open scoped Topology

noncomputable def cycleRate (k : ℕ) : ℝ := 4^k / (2 * k)

noncomputable def cycleShift (k : ℕ) : ℝ :=
  (1 / 15 : ℝ)^k + 2 * (-1 / 5 : ℝ)^k + 2 * (-1 / 3 : ℝ)^k

theorem cycleRate_nonneg (k : ℕ) : 0 ≤ cycleRate k := by unfold cycleRate; positivity

theorem cycleRate_one : cycleRate 1 = 2 := by norm_num [cycleRate]
theorem cycleRate_two : cycleRate 2 = 4 := by norm_num [cycleRate]
theorem cycleShift_one : cycleShift 1 = -1 := by norm_num [cycleShift]
theorem cycleShift_two : cycleShift 2 = 23 / 75 := by norm_num [cycleShift]

theorem cycleShift_abs_le (k : ℕ) : |cycleShift k| ≤ 5 * (1 / 3 : ℝ)^k := by
  let a := (1 / 15 : ℝ)^k
  let b := 2 * (-1 / 5 : ℝ)^k
  let c := 2 * (-1 / 3 : ℝ)^k
  have ha : |a| ≤ (1 / 3 : ℝ)^k := by
    simp only [a, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 15)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hb : |b| ≤ 2 * (1 / 3 : ℝ)^k := by
    simp only [b, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [abs_of_nonpos (by norm_num : (-1 / 5 : ℝ) ≤ 0), neg_div, neg_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
  have hc : |c| = 2 * (1 / 3 : ℝ)^k := by
    simp only [c, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [abs_of_nonpos (by norm_num : (-1 / 3 : ℝ) ≤ 0), neg_div, neg_neg]
  calc
    |cycleShift k| = |a + b + c| := rfl
    _ ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith

theorem cycleShift_lower {k : ℕ} (hk : 3 ≤ k) : (1 / 2 : ℝ) ≤ 1 + cycleShift k := by
  have hpow : (1 / 3 : ℝ)^k ≤ (1 / 3)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have habs := cycleShift_abs_le k
  have hneg := neg_abs_le (cycleShift k)
  norm_num at hpow
  linarith

private noncomputable def term (x : ℝ) (k : ℕ) : ℝ := x^k / (2 * k)

private theorem cycleTerm_expand (k : ℕ) :
    cycleRate k * cycleShift k ^ 2 =
      term (4/225) k + 4 * term (-4/45) k + 4 * term (-4/75) k +
      4 * term (4/9) k + 8 * term (4/15) k + 4 * term (4/25) k := by
  unfold term cycleRate cycleShift
  rw [show (4/225 : ℝ) = 4 * (1/15) * (1/15) by norm_num,
    show (-4/45 : ℝ) = 4 * (1/15) * (-1/3) by norm_num,
    show (-4/75 : ℝ) = 4 * (1/15) * (-1/5) by norm_num,
    show (4/9 : ℝ) = 4 * (-1/3) * (-1/3) by norm_num,
    show (4/15 : ℝ) = 4 * (-1/5) * (-1/3) by norm_num,
    show (4/25 : ℝ) = 4 * (-1/5) * (-1/5) by norm_num]
  simp only [mul_pow]
  ring

private theorem hasSum_term {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => term x (k+1)) (-Real.log (1-x) / 2) := by
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one hx).div_const 2).congr_fun ?_
  intro k
  unfold term
  push_cast
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]

noncomputable def cycleCorrectionSum : ℝ :=
  -(Real.log (221/225) + 4 * Real.log (49/45) + 4 * Real.log (79/75) +
    4 * Real.log (5/9) + 8 * Real.log (11/15) + 4 * Real.log (21/25)) / 2

theorem hasSum_cycleCorrection :
    HasSum (fun j : ℕ => cycleRate (j+1) * cycleShift (j+1)^2) cycleCorrectionSum := by
  have h₁ := hasSum_term (x := 4/225) (by norm_num)
  have h₂ := (hasSum_term (x := -4/45) (by norm_num)).mul_left 4
  have h₃ := (hasSum_term (x := -4/75) (by norm_num)).mul_left 4
  have h₄ := (hasSum_term (x := 4/9) (by norm_num)).mul_left 4
  have h₅ := (hasSum_term (x := 4/15) (by norm_num)).mul_left 8
  have h₆ := (hasSum_term (x := 4/25) (by norm_num)).mul_left 4
  have h := ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  have hval : -Real.log (1-4/225) / 2 + 4 * (-Real.log (1-(-4/45)) / 2) +
      4 * (-Real.log (1-(-4/75)) / 2) + 4 * (-Real.log (1-4/9) / 2) +
      8 * (-Real.log (1-4/15) / 2) + 4 * (-Real.log (1-4/25) / 2) = cycleCorrectionSum := by
    unfold cycleCorrectionSum
    rw [show (1-4/225 : ℝ) = 221/225 by norm_num,
      show (1-(-4/45) : ℝ) = 49/45 by norm_num,
      show (1-(-4/75) : ℝ) = 79/75 by norm_num,
      show (1-4/9 : ℝ) = 5/9 by norm_num,
      show (1-4/15 : ℝ) = 11/15 by norm_num,
      show (1-4/25 : ℝ) = 21/25 by norm_num]
    ring
  rw [← hval]
  exact h.congr_fun (fun j => cycleTerm_expand (j+1))

/-- Inverse-moment uniformity uses a fixed positive lower bound for the tilt factors. -/
theorem summable_cycleCorrection_tail :
    Summable (fun j : ℕ => cycleRate (j+3) * cycleShift (j+3)^2) := by
  exact (summable_nat_add_iff (f := fun j => cycleRate (j+1) * cycleShift (j+1)^2) 2).mpr
    hasSum_cycleCorrection.summable

/-- The first two cycle lengths and the longer-cycle tail give the full correction. -/
theorem cycleCorrectionSum_split :
    2 + 4 * (23/75 : ℝ)^2 + (∑' j : ℕ, cycleRate (j+3) * cycleShift (j+3)^2) =
      cycleCorrectionSum := by
  have h := hasSum_cycleCorrection.summable.sum_add_tsum_nat_add 2
  rw [hasSum_cycleCorrection.tsum_eq] at h
  simpa [Finset.sum_range_succ, cycleRate_one, cycleRate_two, cycleShift_one, cycleShift_two] using h

/-- Exact square of the normalized second moment constant in (2.3). -/
theorem exp_cycleCorrectionSum_sq :
    (Real.exp cycleCorrectionSum)^2 = (3^26 * 5^26 : ℝ) / (7^12 * 11^8 * 79^4 * 13 * 17) := by
  let P : ℝ := (221/225) * (49/45)^4 * (79/75)^4 * (5/9)^4 * (11/15)^8 * (21/25)^4
  have hP : 0 < P := by dsimp [P]; positivity
  have hlog : Real.log P = -(cycleCorrectionSum + cycleCorrectionSum) := by
    unfold P cycleCorrectionSum
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  calc
    _ = Real.exp (cycleCorrectionSum + cycleCorrectionSum) := by rw [Real.exp_add, pow_two]
    _ = Real.exp (-Real.log P) := by rw [hlog, neg_neg]
    _ = P⁻¹ := by rw [Real.exp_neg, Real.exp_log hP]
    _ = _ := by norm_num [P]

/-- Positive square root of the exact value in (2.3). -/
theorem exp_cycleCorrectionSum :
    Real.exp cycleCorrectionSum = (3^13 * 5^13 : ℝ) / (7^6 * 11^4 * 79^2 * Real.sqrt (13*17)) := by
  let R : ℝ := (3^13 * 5^13) / (7^6 * 11^4 * 79^2 * Real.sqrt (13*17))
  have hR : 0 < R := by dsimp [R]; positivity
  have hsq : R^2 = (3^26 * 5^26 : ℝ) / (7^12 * 11^8 * 79^4 * 13 * 17) := by
    dsimp [R]
    simp only [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 13*17 by norm_num)]
    norm_num
  change Real.exp cycleCorrectionSum = R
  by_contra hne
  apply mul_ne_zero (sub_ne_zero.mpr hne) (ne_of_gt (add_pos (Real.exp_pos _) hR))
  nlinarith [exp_cycleCorrectionSum_sq]

end OpenProblems.QEDE060
