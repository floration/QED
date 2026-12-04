import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform logarithmic error in Stirling's approximation
-/

open scoped Nat

namespace QEDE060

noncomputable def logFactorialRemainder (n : ℕ) : ℝ :=
  Real.log (n ! : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - n)

theorem logFactorialRemainder_nonneg (n : ℕ) : 0 ≤ logFactorialRemainder n := by
  cases n with
  | zero => simp [logFactorialRemainder]
  | succ k =>
    have h := Stirling.le_log_factorial_stirling (Nat.succ_ne_zero k)
    have hlog : 0 ≤ Real.log (k.succ : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
    have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    unfold logFactorialRemainder
    linarith only [h, hlog, hpi]

theorem logFactorialRemainder_le (n : ℕ) :
    logFactorialRemainder n ≤ 1 + (1 / 2 : ℝ) * Real.log n := by
  cases n with
  | zero => simp [logFactorialRemainder]
  | succ k =>
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
    change Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
    have hk : (↑(k + 1) : ℝ) ≠ 0 := by positivity
    rw [Stirling.log_stirlingSeq_formula (k + 1), Stirling.stirlingSeq_one,
      Real.log_div hk (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hk,
      Real.log_div (Real.exp_pos 1).ne' (by positivity : Real.sqrt 2 ≠ 0), Real.log_exp,
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    unfold logFactorialRemainder
    linarith only [h]

theorem logFactorialRemainder_le_of_le {n N : ℕ} (h : n ≤ N) :
    logFactorialRemainder n ≤ 1 + (1 / 2 : ℝ) * Real.log (N + 1) := by
  by_cases hz : n = 0
  · have hlog : 0 ≤ Real.log (N + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N))
    simp only [hz, logFactorialRemainder, Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero,
      sub_zero]
    linarith only [hlog]
  · have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hle : (n : ℝ) ≤ N + 1 := by exact_mod_cast h.trans (Nat.le_succ N)
    exact (logFactorialRemainder_le n).trans (by linarith only [Real.log_le_log hn hle])

end QEDE060
