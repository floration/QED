import Solutions.QEDE060.FixedPointLog
import Solutions.QEDE060.OverlapGrid

/-!
# Strict vertex checks

The stored plane coefficients have scale `2 * certificateLogScale`.
All comparisons are made after clearing the common overlap denominator.
-/

open Finset

namespace QEDE060

noncomputable def uniformLogValue : ℝ :=
  Real.log 900 + (5 / 2 : ℝ) * (Real.log 5 - Real.log 4) - (3 / 2 : ℝ) * Real.log 9

def uniformLogLower : ℤ :=
  2 * (fixedPointLog 900).1 + 5 * (fixedPointLog 5).1 -
    5 * (fixedPointLog 4).2 - 3 * (fixedPointLog 9).2

theorem uniformLogLower_le :
    (uniformLogLower : ℝ) ≤ 2 * certificateLogScale * uniformLogValue := by
  have h₉₀₀ := (fixedPointLog_sound 900 (by decide)).1
  have h₅ := (fixedPointLog_sound 5 (by decide)).1
  have h₄ := (fixedPointLog_sound 4 (by decide)).2
  have h₉ := (fixedPointLog_sound 9 (by decide)).2
  simp only [uniformLogLower, uniformLogValue, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat]
  linear_combination 2 * h₉₀₀ + 5 * h₅ + 5 * h₄ + 3 * h₉

def scaledEntropyUpper (numerator denominator : ℕ) : ℤ :=
  if numerator = 0 then 0 else
    let g := Nat.gcd numerator denominator
    3 * numerator * (fixedPointLogRatio (numerator / g) (denominator / g)).2

theorem scaledEntropyUpper_sound (numerator denominator : ℕ) (hd : 0 < denominator) :
    3 * numerator * ((certificateLogScale : ℝ) * Real.log ((numerator : ℝ) / denominator)) ≤
      (scaledEntropyUpper numerator denominator : ℝ) := by
  by_cases hn : numerator = 0
  · simp [hn, scaledEntropyUpper]
  let g := Nat.gcd numerator denominator
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  have hn_eq : numerator / g * g = numerator := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd_eq : denominator / g * g = denominator := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hn' : 0 < numerator / g := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hn (by simpa [hz] using hn_eq.symm)
  have hd' : 0 < denominator / g := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hd.ne' (by simpa [hz] using hd_eq.symm)
  have hratio : ((numerator / g : ℕ) : ℝ) / ((denominator / g : ℕ) : ℝ) =
      (numerator : ℝ) / denominator := by
    have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    calc
      _ = (((numerator / g : ℕ) : ℝ) * g) / (((denominator / g : ℕ) : ℝ) * g) :=
        (mul_div_mul_right _ _ hg').symm
      _ = _ := by rw [← Nat.cast_mul, ← Nat.cast_mul, hn_eq, hd_eq]
  have h := (fixedPointLogRatio_sound (numerator / g) (denominator / g) hn' hd').2
  rw [hratio] at h
  simp only [scaledEntropyUpper, if_neg hn, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def vertexScore (denominator : ℕ) (n : ColourPair → ℕ) (plane : ColourPair → ℤ) : ℤ :=
  ∑ p, ((n p : ℤ) * plane p + scaledEntropyUpper (n p) denominator)

def OverlapGrid.strictVertices (g : OverlapGrid) (plane : ColourPair → ℤ) : Bool :=
  decide (∀ j, vertexScore g.overlapDenominator (g.numerator j) plane <
    g.overlapDenominator * uniformLogLower)

noncomputable def planeReal (plane : ColourPair → ℤ) (p : ColourPair) : ℝ :=
  (plane p : ℝ) / (2 * certificateLogScale)

theorem OverlapGrid.strictVertices_sound {g : OverlapGrid} (hd : 0 < g.denominator)
    {plane : ColourPair → ℤ} (h : g.strictVertices plane = true) :
    ∀ x ∈ cellHull g.realize, overlapEnvelope (planeReal plane) x < uniformLogValue := by
  apply overlapEnvelope_lt_on_cell (fun j p => div_nonneg (by positivity) (by positivity))
  intro j
  let d := g.overlapDenominator
  have hdₙ : 0 < d := Nat.mul_pos (by decide) hd
  have hdᵣ : 0 < (d : ℝ) := by exact_mod_cast hdₙ
  have hscale : 0 < (certificateLogScale : ℝ) := by norm_num [certificateLogScale]
  have hcheck := (of_decide_eq_true h) j
  have hchecked : (vertexScore d (g.numerator j) plane : ℝ) < d * (uniformLogLower : ℝ) := by
    exact_mod_cast hcheck
  apply (mul_lt_mul_iff_of_pos_left (show 0 < (2 * certificateLogScale : ℝ) * d by positivity)).mp
  calc
    _ = ∑ p : ColourPair, ((g.numerator j p : ℝ) * (plane p : ℝ) +
        3 * g.numerator j p * ((certificateLogScale : ℝ) * Real.log ((g.numerator j p : ℝ) / d))) := by
      unfold overlapEnvelope
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      change (2 * certificateLogScale : ℝ) * d *
        ((g.numerator j p : ℝ) / d * ((plane p : ℝ) / (2 * certificateLogScale)) +
          (3 / 2 : ℝ) * ((g.numerator j p : ℝ) / d * Real.log ((g.numerator j p : ℝ) / d))) = _
      field_simp [hdᵣ.ne', hscale.ne']
    _ ≤ (vertexScore d (g.numerator j) plane : ℝ) := by
      simp only [vertexScore, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      exact sum_le_sum fun p _ => add_le_add_right (scaledEntropyUpper_sound _ _ hdₙ) _
    _ < d * (uniformLogLower : ℝ) := hchecked
    _ ≤ d * (2 * certificateLogScale * uniformLogValue) :=
      mul_le_mul_of_nonneg_left uniformLogLower_le hdᵣ.le
    _ = _ := by ring

end QEDE060
