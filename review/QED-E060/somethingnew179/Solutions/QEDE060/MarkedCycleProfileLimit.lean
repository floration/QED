import Mathlib.Data.Nat.Factorial.BigOperators
import Solutions.QEDE060.MarkedRainbowCoefficient

/-!
# Asymptotic weight of one fixed marked colour profile

Vertex placements give falling factorials. Removing prescribed pairs
gives reciprocal falling factorials. When their total sizes agree,
their powers of m cancel. The remaining factors are fixed polynomial
values at one.
-/

open Filter Polynomial
open scoped Nat Topology

namespace OpenProblems.QEDE060.MarkedRainbowCoefficient

open FirstMomentCoefficient

theorem tendsto_descFactorial_scaled (a r : ℕ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => ((a*m : ℕ).descFactorial r : ℝ) / (m : ℝ)^r) atTop
      (𝓝 ((a : ℝ)^r)) := by
  have hmInv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh (i : ℕ) : Tendsto (fun m : ℕ => (a : ℝ) - (i : ℝ) / (m : ℝ)) atTop (𝓝 (a : ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (a : ℝ))).sub (hmInv.const_mul (i : ℝ))
  have h : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range r, ((a : ℝ) - (i : ℝ) / m)) atTop
      (𝓝 ((a : ℝ)^r)) := by
    simpa only [Finset.prod_const,Finset.card_range] using
      tendsto_finsetProd (Finset.range r) (fun i _ => hh i)
  apply h.congr'
  filter_upwards [eventually_gt_atTop r] with m hm
  have hmul : m ≤ a*m := by simpa using Nat.mul_le_mul_right m ha
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,
    show (m : ℝ)^r = ∏ _i ∈ Finset.range r, (m : ℝ) by simp,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' : i < r := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ a*m),Nat.cast_mul]
  field_simp

theorem tendsto_factorial_ratio_scaled (a r : ℕ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (((a*m-r)! : ℝ) / ((a*m)! : ℝ)) * (m : ℝ)^r) atTop
      (𝓝 ((1 : ℝ)/(a : ℝ)^r)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_descFactorial_scaled a r ha) (by positivity)
  apply h.congr'
  filter_upwards [eventually_gt_atTop r] with m hm
  have hmul : m ≤ a*m := by simpa using Nat.mul_le_mul_right m ha
  have hr : r ≤ a*m := by omega
  have hf : (((a*m-r)! : ℕ) : ℝ) * ((a*m : ℕ).descFactorial r : ℝ) = ((a*m)! : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hr
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hdesc : ((a*m : ℕ).descFactorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hr).ne'
  change 1 / (((a*m : ℕ).descFactorial r : ℝ)/(m : ℝ)^r) =
    (((a*m-r)! : ℝ)/((a*m)! : ℝ)) * (m : ℝ)^r
  rw [← hf]
  field_simp [hm₀,hdesc]

/-- Fixed colour profiles retain exactly the factors from the marked polynomials. -/
theorem tendsto_colour_profile_weight {ι : Type*} [Fintype ι]
    (Q : ι → ℤ[X]) (s u : ι → ℕ) (ℓ : ι → ℤ) (hsu : (∑ c, u c) = ∑ c, s c) :
    Tendsto (fun m : ℕ => (20 : ℝ)^(∑ c, s c) * ∏ c,
      ((2*m : ℕ).descFactorial (s c) : ℝ) *
        ((markedCoefficient (Q c) (s c) (ℓ c) m : ℝ) / (coefficient m : ℝ)) *
        (((5*m-u c)! : ℝ) / ((5*m)! : ℝ))) atTop
      (𝓝 ((8 : ℝ)^(∑ c, s c) * ∏ c, (((Q c).eval 1 : ℤ) : ℝ) / 30^(s c))) := by
  have hc (c : ι) := ((tendsto_descFactorial_scaled 2 (s c) (by decide)).mul
    (markedCoefficient_ratio_tendsto (Q c) (s c) (ℓ c))).mul
      (tendsto_factorial_ratio_scaled 5 (u c) (by decide))
  have hl := (tendsto_finsetProd Finset.univ (fun c _ => hc c)).const_mul ((20 : ℝ)^(∑ c, s c))
  have hlim :
      (20 : ℝ)^(∑ c, s c) * ∏ c,
        ((2 : ℝ)^(s c) * ((((Q c).eval 1 : ℤ) : ℝ) / 30^(s c)) * ((1 : ℝ) / 5^(u c))) =
      (8 : ℝ)^(∑ c, s c) * ∏ c, ((((Q c).eval 1 : ℤ) : ℝ) / 30^(s c)) := by
    simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,hsu,Finset.prod_const_one]
    rw [show (8 : ℝ) = 20*2/5 by norm_num,div_pow,mul_pow]
    ring
  change Tendsto _ atTop (𝓝 ((20 : ℝ)^(∑ c, s c) * ∏ c,
    ((2 : ℝ)^(s c) * ((((Q c).eval 1 : ℤ) : ℝ) / 30^(s c)) * ((1 : ℝ) / 5^(u c))))) at hl
  rw [hlim] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,hsu]
  field_simp [hm₀]

end OpenProblems.QEDE060.MarkedRainbowCoefficient
