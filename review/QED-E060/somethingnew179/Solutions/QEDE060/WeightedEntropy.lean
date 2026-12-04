import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gibbs inequality for a spectrum distribution

This is the entropy bound used before applying concavity of the transformed
partition function. Zero probabilities contribute zero to weighted entropy.
-/

open Finset

namespace QEDE060

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

noncomputable def weightedEntropy (p weight : σ → ℝ) : ℝ :=
  ∑ s, p s * (Real.log (weight s) - Real.log (p s))

theorem relative_log_sum_nonpos (p q : σ → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 < q s) (hp₁ : ∑ s, p s = 1) (hq₁ : ∑ s, q s = 1) :
    (∑ s, p s * (Real.log (q s) - Real.log (p s))) ≤ 0 := by
  have hterm (s : σ) : p s * (Real.log (q s) - Real.log (p s)) ≤ q s - p s := by
    by_cases hz : p s = 0
    · simpa [hz] using (hq s).le
    have hs : 0 < p s := lt_of_le_of_ne (hp s) (Ne.symm hz)
    rw [← Real.log_div (hq s).ne' hz]
    calc
      _ ≤ p s * (q s / p s - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq s) hs)) hs.le
      _ = q s - p s := by field_simp
  calc
    _ ≤ ∑ s, (q s - p s) := sum_le_sum fun s _ => hterm s
    _ = 0 := by rw [sum_sub_distrib, hq₁, hp₁, sub_self]

noncomputable def tiltWeight (weight : σ → ℝ) (counts : σ → ι → ℕ) (x : ι → ℝ) (s : σ) : ℝ :=
  weight s * ∏ i, x i ^ counts s i

noncomputable def tiltPartition (weight : σ → ℝ) (counts : σ → ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∑ s, tiltWeight weight counts x s

theorem tiltPartition_pos [Nonempty σ] {weight : σ → ℝ} (hw : ∀ s, 0 < weight s)
    (counts : σ → ι → ℕ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < tiltPartition weight counts x := by
  exact sum_pos (fun s _ => mul_pos (hw s) (prod_pos fun i _ => pow_pos (hx i) _)) univ_nonempty

/-- Normalizing the tilted weights bounds entropy at an arbitrary reference. -/
theorem entropy_le_log_partition [Nonempty σ] (p weight : σ → ℝ) (counts : σ → ι → ℕ)
    (x : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1)
    (hw : ∀ s, 0 < weight s) (hx : ∀ i, 0 < x i) :
    weightedEntropy p weight ≤ Real.log (tiltPartition weight counts x) -
      ∑ i, (∑ s, p s * counts s i) * Real.log (x i) := by
  let Z := tiltPartition weight counts x
  let q s := tiltWeight weight counts x s / Z
  have hZ : 0 < Z := tiltPartition_pos hw counts hx
  have htilt (s : σ) : 0 < tiltWeight weight counts x s :=
    mul_pos (hw s) (prod_pos fun i _ => pow_pos (hx i) _)
  have hq : ∀ s, 0 < q s := fun s => div_pos (htilt s) hZ
  have hq₁ : ∑ s, q s = 1 := by
    change (∑ s, tiltWeight weight counts x s / Z) = 1
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  have hlog (s : σ) : Real.log (q s) =
      Real.log (weight s) + (∑ i, counts s i * Real.log (x i)) - Real.log Z := by
    rw [show q s = tiltWeight weight counts x s / Z from rfl, Real.log_div (htilt s).ne' hZ.ne']
    rw [tiltWeight, Real.log_mul (hw s).ne'
      (prod_ne_zero_iff.mpr fun i _ => (pow_pos (hx i) _).ne'), Real.log_prod]
    · simp [Real.log_pow]
    · exact fun i _ => (pow_pos (hx i) _).ne'
  have hrel := relative_log_sum_nonpos p q hp hq hp₁ hq₁
  simp_rw [hlog] at hrel
  have heq :
      (∑ s, p s * (Real.log (weight s) + (∑ i, counts s i * Real.log (x i)) -
        Real.log Z - Real.log (p s))) =
      weightedEntropy p weight + (∑ i, (∑ s, p s * counts s i) * Real.log (x i)) - Real.log Z := by
    calc
      _ = (∑ s, p s * (Real.log (weight s) - Real.log (p s))) +
          (∑ s, ∑ i, p s * (counts s i * Real.log (x i))) - ∑ s, p s * Real.log Z := by
        simp only [← sum_sub_distrib, ← sum_add_distrib, ← mul_sum]
        exact sum_congr rfl fun s _ => by ring
      _ = _ := by
        rw [sum_comm (s := (univ : Finset σ)) (t := (univ : Finset ι)), ← sum_mul, hp₁, one_mul]
        unfold weightedEntropy
        congr 2
        exact sum_congr rfl fun i _ => by simp [sum_mul, mul_assoc]
  rw [heq] at hrel
  exact le_sub_iff_add_le.mpr (sub_nonpos.mp hrel)

end QEDE060
