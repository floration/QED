import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity from the three leading minors

The covariance certificate is applied on the three independent
coordinates of the tangent space. This is the required order-three
case of Sylvester's criterion.
-/

namespace QEDE060

theorem quadratic_pos_of_leading_minors
    (a b c d e f : ℝ)
    (ha : 0 < a) (h₂ : 0 < a * d - b ^ 2)
    (h₃ : 0 < a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c))
    (r s t : ℝ) (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    0 < a * r ^ 2 + 2 * b * r * s + 2 * c * r * t + d * s ^ 2 +
      2 * e * s * t + f * t ^ 2 := by
  let Δ := a * d - b ^ 2
  let D := a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)
  have hΔ : 0 < Δ := h₂
  have hD : 0 < D := h₃
  have split :
      a * r ^ 2 + 2 * b * r * s + 2 * c * r * t + d * s ^ 2 +
        2 * e * s * t + f * t ^ 2 =
      a * (r + b / a * s + c / a * t) ^ 2 +
        Δ / a * (s + (a * e - b * c) / Δ * t) ^ 2 +
        D / Δ * t ^ 2 := by
    change _ = _ + (a * d - b ^ 2) / a *
      (s + (a * e - b * c) / (a * d - b ^ 2) * t) ^ 2 +
      (a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)) /
        (a * d - b ^ 2) * t ^ 2
    field_simp [ha.ne', h₂.ne']
    ring
  rw [split]
  have h₁₀ := mul_nonneg ha.le (sq_nonneg (r + b / a * s + c / a * t))
  have h₂₀ := mul_nonneg (div_nonneg hΔ.le ha.le) (sq_nonneg (s + (a * e - b * c) / Δ * t))
  by_cases ht : t = 0
  · simp only [ht, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h₁₀ ⊢
    by_cases hs : s = 0
    · have hr : r ≠ 0 := by simpa [ht, hs] using hne
      simpa [hs] using mul_pos ha (sq_pos_of_ne_zero hr)
    · have hpos := mul_pos (div_pos hΔ ha) (sq_pos_of_ne_zero hs)
      exact add_pos_of_nonneg_of_pos h₁₀ hpos
  · have hpos := mul_pos (div_pos hD hΔ) (sq_pos_of_ne_zero ht)
    exact add_pos_of_nonneg_of_pos (add_nonneg h₁₀ h₂₀) hpos

end QEDE060
