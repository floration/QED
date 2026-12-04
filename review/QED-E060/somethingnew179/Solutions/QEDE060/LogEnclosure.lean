import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logarithm enclosures for the overlap certificate

After binary range reduction, the certificate uses a 48-term odd-power
series with argument in `[0, 1/3]`. The remainder is at most one unit
at the integer scale `10^45`.
-/

namespace QEDE060

/-- The 48-term rational expression used to enclose a logarithm. -/
noncomputable def logSeries (z : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 48, z ^ (2 * i + 1) / (2 * i + 1)

theorem logSeries_enclosure (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3) :
    logSeries z ≤ Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤ logSeries z + (1 / 10 ^ 45 : ℝ) := by
  have hlt : z < 1 := by linarith
  have hlo := Real.sum_range_le_log_div hz₀ hlt 48
  have hhi := Real.log_div_le_sum_range_add hz₀ hlt 48
  have hremainder : z ^ 97 / (1 - z ^ 2) ≤ (1 / 10 ^ 45 : ℝ) / 2 := by
    calc
      _ ≤ (1 / 3 : ℝ) ^ 97 / (1 - (1 / 3 : ℝ) ^ 2) := by
        gcongr
      _ ≤ _ := by norm_num
  norm_num only at hhi
  unfold logSeries
  exact ⟨by linarith only [hlo], by linarith only [hhi, hremainder]⟩

/-- Binary range reduction uses this interval for the mantissa and for `log 2`. -/
theorem logSeries_enclosure_of_one_le (r : ℝ) (hlo : 1 ≤ r) (hhi : r ≤ 2) :
    logSeries ((r - 1) / (r + 1)) ≤ Real.log r ∧
    Real.log r ≤ logSeries ((r - 1) / (r + 1)) + (1 / 10 ^ 45 : ℝ) := by
  have hd : 0 < r + 1 := by linarith
  have hz₀ : 0 ≤ (r - 1) / (r + 1) := div_nonneg (by linarith) hd.le
  have hz₁ : (r - 1) / (r + 1) ≤ 1 / 3 := by
    rw [div_le_iff₀ hd]
    linarith
  have hden : 1 - (r - 1) / (r + 1) ≠ 0 := by linarith
  have heq : (1 + (r - 1) / (r + 1)) / (1 - (r - 1) / (r + 1)) = r := by
    field_simp [hd.ne', hden]
    ring
  simpa only [heq] using logSeries_enclosure ((r - 1) / (r + 1)) hz₀ hz₁

end QEDE060
