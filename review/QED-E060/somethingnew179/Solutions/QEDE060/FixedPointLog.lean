import Solutions.QEDE060.LogEnclosure
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Integer logarithm bounds for the overlap certificate

The computation uses only natural-number arithmetic. Its analytic part is
the 48-term remainder estimate in `LogEnclosure`.
-/

namespace QEDE060

def certificateLogScale : ℕ := 10 ^ 34

private def seriesScale : ℕ := 10 ^ 45
private def scaleRatio : ℕ := 10 ^ 11

local notation "T" => (seriesScale : ℝ)

private theorem seriesScale_pos : 0 < T := by norm_num [seriesScale]

private def accumulate (square power index : ℕ) : ℕ → ℕ
  | 0 => 0
  | remaining + 1 =>
      power / (2 * index + 1) +
        accumulate square (power * square / seriesScale) (index + 1) remaining

private def oddPower (square power : ℕ) : ℕ → ℕ
  | 0 => power
  | index + 1 => oddPower square power index * square / seriesScale

private theorem oddPower_shift (square power index : ℕ) :
    oddPower square (power * square / seriesScale) index =
      oddPower square power (index + 1) := by
  induction index with
  | zero => rfl
  | succ index ih => simp only [oddPower, ih]

private theorem accumulate_eq_sum (square power index remaining : ℕ) :
    accumulate square power index remaining =
      ∑ i ∈ Finset.range remaining, oddPower square power i / (2 * (index + i) + 1) := by
  induction remaining generalizing power index with
  | zero => simp [accumulate]
  | succ remaining ih =>
      rw [accumulate, Finset.sum_range_succ', ih, add_comm]
      simp only [oddPower, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [oddPower_shift]
      congr 2
      omega

private theorem natDiv_enclosure (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧
      (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hr : 0 < (b : ℝ) := by exact_mod_cast hb
  have h : (a : ℝ) < (b : ℝ) * (((a / b : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ a hb
  apply (div_le_iff₀ hr).2
  linarith only [h, mul_comm (b : ℝ) (((a / b : ℕ) : ℝ) + 1)]

private theorem square_enclosure (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3)
    (power : ℕ) (hp₀ : (power : ℝ) ≤ T * z)
    (hp₁ : T * z ≤ (power : ℝ) + 1) :
    let square := power * power / seriesScale
    (square : ℝ) ≤ T * z ^ 2 ∧ T * z ^ 2 ≤ (square : ℝ) + 2 := by
  have hT := seriesScale_pos
  have hd := natDiv_enclosure (power * power) seriesScale
    (by exact_mod_cast hT)
  push_cast at hd
  have hp_nonneg : 0 ≤ (power : ℝ) := by positivity
  have hp_div : (power : ℝ) / T ≤ z := (div_le_iff₀ hT).2 (by linarith)
  have hsum₀ : 0 ≤ z + (power : ℝ) / T := add_nonneg hz₀ (by positivity)
  have hsum₁ : z + (power : ℝ) / T ≤ 2 / 3 := by linarith
  have herr :
      T * z ^ 2 - (power : ℝ) * power / T =
        (T * z - power) * (z + (power : ℝ) / T) := by
    field_simp [hT.ne']
    ring
  have herr₀ : 0 ≤ T * z ^ 2 - (power : ℝ) * power / T := by
    rw [herr]
    exact mul_nonneg (by linarith) hsum₀
  have herr₁ : T * z ^ 2 - (power : ℝ) * power / T ≤ 2 / 3 := by
    rw [herr]
    calc
      _ ≤ 1 * (z + (power : ℝ) / T) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum₀
      _ ≤ _ := by linarith
  exact ⟨by linarith only [hd.1, herr₀], by linarith only [hd.2, herr₁]⟩

private theorem oddPower_enclosure (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3)
    (square power : ℕ) (hs₀ : (square : ℝ) ≤ T * z ^ 2)
    (hs₁ : T * z ^ 2 ≤ (square : ℝ) + 2)
    (hp₀ : (power : ℝ) ≤ T * z) (hp₁ : T * z ≤ (power : ℝ) + 1) (i : ℕ) :
    (oddPower square power i : ℝ) ≤ T * z ^ (2 * i + 1) ∧
      T * z ^ (2 * i + 1) ≤ (oddPower square power i : ℝ) + 2 := by
  induction i with
  | zero =>
      simp only [mul_zero, zero_add, pow_one, oddPower]
      exact ⟨hp₀, by linarith only [hp₁]⟩
  | succ i ih =>
      let p := oddPower square power i
      have hT := seriesScale_pos
      have h₀ : (p : ℝ) ≤ T * z ^ (2 * i + 1) := ih.1
      have h₁ : T * z ^ (2 * i + 1) ≤ (p : ℝ) + 2 := ih.2
      have hzpow : z ^ (2 * i + 1) ≤ z := by
        calc
          _ ≤ z ^ (1 : ℕ) := pow_le_pow_of_le_one hz₀ (by linarith) (by omega)
          _ = _ := pow_one z
      have hpdiv : (p : ℝ) / T ≤ 1 / 3 := by
        refine (div_le_iff₀ hT).2 ?_
        calc
          (p : ℝ) ≤ T * z ^ (2 * i + 1) := h₀
          _ ≤ T * (1 / 3) := mul_le_mul_of_nonneg_left (hzpow.trans hz₁) hT.le
          _ = _ := mul_comm _ _
      have hzsq : z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
      have herror :
          T * z ^ (2 * (i + 1) + 1) - (p : ℝ) * square / T =
            (T * z ^ (2 * i + 1) - p) * z ^ 2 +
              (p : ℝ) / T * (T * z ^ 2 - square) := by
        rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
        field_simp [hT.ne']
        ring
      have hd := natDiv_enclosure (p * square) seriesScale (by exact_mod_cast hT)
      push_cast at hd
      have herr₀ : 0 ≤ T * z ^ (2 * (i + 1) + 1) - (p : ℝ) * square / T := by
        rw [herror]
        apply add_nonneg
        · exact mul_nonneg (by linarith only [h₀]) (sq_nonneg z)
        · exact mul_nonneg (by positivity) (by linarith only [hs₀])
      have herr₁ : T * z ^ (2 * (i + 1) + 1) - (p : ℝ) * square / T ≤ 1 := by
        rw [herror]
        calc
          _ ≤ 2 * (1 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) * 2 := by
            apply add_le_add
            · exact mul_le_mul (by linarith only [h₁]) hzsq (sq_nonneg z) (by norm_num)
            · exact mul_le_mul hpdiv (by linarith only [hs₁])
                (by linarith only [hs₀]) (by norm_num)
          _ ≤ _ := by norm_num
      change ((p * square / seriesScale : ℕ) : ℝ) ≤ _ ∧
        _ ≤ ((p * square / seriesScale : ℕ) : ℝ) + 2
      exact ⟨by linarith only [hd.1, herr₀], by linarith only [hd.2, herr₁]⟩

/-- Integer bounds at the internal scale for `log ((1+z)/(1-z))`. -/
def seriesLogBounds (numerator denominator : ℕ) : ℕ × ℕ :=
  if numerator = 0 then (0, 0)
  else
    let power := numerator * seriesScale / denominator
    let square := power * power / seriesScale
    let lower := 2 * accumulate square power 0 48
    (lower, lower + 6 * 48 + 1)

theorem seriesLogBounds_sound (numerator denominator : ℕ) (hd : 0 < denominator)
    (h : 3 * numerator ≤ denominator) :
    let z := (numerator : ℝ) / denominator
    ((seriesLogBounds numerator denominator).1 : ℝ) ≤
      T * Real.log ((1 + z) / (1 - z)) ∧
    T * Real.log ((1 + z) / (1 - z)) ≤
      ((seriesLogBounds numerator denominator).2 : ℝ) := by
  by_cases hn : numerator = 0
  · simp [hn, seriesLogBounds]
  let z : ℝ := (numerator : ℝ) / denominator
  let power := numerator * seriesScale / denominator
  let square := power * power / seriesScale
  have hT := seriesScale_pos
  have hdR : 0 < (denominator : ℝ) := by exact_mod_cast hd
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ 1 / 3 := by
    have hR : 3 * (numerator : ℝ) ≤ (denominator : ℝ) := by exact_mod_cast h
    exact (div_le_iff₀ hdR).2 (by linarith)
  have hp := natDiv_enclosure (numerator * seriesScale) denominator hd
  push_cast at hp
  have hscaled : (numerator : ℝ) * T / denominator = T * z := by
    dsimp [z]
    rw [mul_comm (numerator : ℝ) T, mul_div_assoc]
  rw [hscaled] at hp
  have hs := square_enclosure z hz₀ hz₁ power hp.1 hp.2
  have hterm (i : ℕ) :
      ((oddPower square power i / (2 * i + 1) : ℕ) : ℝ) ≤
          T * z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ∧
        T * z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
          ((oddPower square power i / (2 * i + 1) : ℕ) : ℝ) + 3 := by
    have ho := oddPower_enclosure z hz₀ hz₁ square power hs.1 hs.2 hp.1 hp.2 i
    have hden : 0 < 2 * (i : ℝ) + 1 := by positivity
    have hi := natDiv_enclosure (oddPower square power i) (2 * i + 1) (by omega)
    push_cast at hi
    refine ⟨hi.1.trans (div_le_div_of_nonneg_right ho.1 hden.le), ?_⟩
    have herror : T * z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
        (oddPower square power i : ℝ) / (2 * (i : ℝ) + 1) + 2 := by
      have hi₀ : 0 ≤ (i : ℝ) := by positivity
      have hgap : (T * z ^ (2 * i + 1) - oddPower square power i) /
          (2 * (i : ℝ) + 1) ≤ 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [ho.2, hi₀]
      rw [sub_div] at hgap
      linarith only [hgap]
    linarith only [herror, hi.2]
  have hsum₀ := Finset.sum_le_sum (s := Finset.range 48) (fun i _ => (hterm i).1)
  have hsum₁ := Finset.sum_le_sum (s := Finset.range 48) (fun i _ => (hterm i).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum₁
  have hacc : (accumulate square power 0 48 : ℝ) =
      ∑ i ∈ Finset.range 48, ((oddPower square power i / (2 * i + 1) : ℕ) : ℝ) := by
    rw [accumulate_eq_sum, Nat.cast_sum]
    simp only [zero_add]
  have hseries : T * logSeries z =
      2 * ∑ i ∈ Finset.range 48, T * z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    unfold logSeries
    rw [← mul_assoc, mul_comm T 2, mul_assoc, Finset.mul_sum]
    simp only [mul_div_assoc]
  have hlog := logSeries_enclosure z hz₀ hz₁
  have hlog₀ := mul_le_mul_of_nonneg_left hlog.1 hT.le
  have hlog₁ := mul_le_mul_of_nonneg_left hlog.2 hT.le
  rw [mul_add, hseries] at hlog₁
  rw [hseries] at hlog₀
  have hunit : T * (1 / (10 : ℝ) ^ 45) = 1 := by norm_num [seriesScale]
  rw [hunit] at hlog₁
  rw [← hacc] at hsum₀ hsum₁
  have hfinal :
      2 * (accumulate square power 0 48 : ℝ) ≤ T * Real.log ((1 + z) / (1 - z)) ∧
      T * Real.log ((1 + z) / (1 - z)) ≤ 2 * (accumulate square power 0 48 : ℝ) + 6 * 48 + 1 :=
    ⟨by linarith only [hsum₀, hlog₀], by linarith only [hsum₁, hlog₁]⟩
  simpa only [seriesLogBounds, if_neg hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Prod.fst, Prod.snd, power, square, z] using hfinal

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private theorem le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  have hrem := Nat.mod_lt (a + b - 1) hb
  have hdecomp := Nat.div_add_mod (a + b - 1) b
  have h : a ≤ b * ((a + b - 1) / b) := by omega
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_iff₀ hb').2
  rw [mul_comm]
  exact_mod_cast h

private def logTwoBounds : ℕ × ℕ := seriesLogBounds 1 3

/-- Integer bounds for a positive input's logarithm at scale `certificateLogScale`. -/
def fixedPointLog (argument : ℕ) : ℕ × ℕ :=
  let exponent := argument.log2
  let power := 2 ^ exponent
  let mantissa := seriesLogBounds (argument - power) (argument + power)
  ((mantissa.1 + exponent * logTwoBounds.1) / scaleRatio,
    ceilDiv (mantissa.2 + exponent * logTwoBounds.2) scaleRatio)

theorem fixedPointLog_sound (argument : ℕ) (ha : 0 < argument) :
    ((fixedPointLog argument).1 : ℝ) ≤ (certificateLogScale : ℝ) * Real.log argument ∧
      (certificateLogScale : ℝ) * Real.log argument ≤ ((fixedPointLog argument).2 : ℝ) := by
  let k := argument.log2
  let p : ℕ := 2 ^ k
  let z := ((argument - p : ℕ) : ℝ) / ((argument + p : ℕ) : ℝ)
  have hp₀ : 0 < p := by dsimp [p]; positivity
  have hp : p ≤ argument := Nat.log2_self_le ha.ne'
  have hp₂ : argument < 2 * p := by
    have ht := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) argument
    rw [← Nat.log2_eq_log_two, pow_succ, mul_comm] at ht
    exact ht
  have h3 : 3 * (argument - p) ≤ argument + p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have haR : 0 < (argument : ℝ) := by exact_mod_cast ha
  have happ := seriesLogBounds_sound (argument - p) (argument + p) (by omega) h3
  change ((seriesLogBounds (argument - p) (argument + p)).1 : ℝ) ≤
      T * Real.log ((1 + z) / (1 - z)) ∧
    T * Real.log ((1 + z) / (1 - z)) ≤
      ((seriesLogBounds (argument - p) (argument + p)).2 : ℝ) at happ
  have hfrac : (1 + z) / (1 - z) = (argument : ℝ) / p := by
    have hsum : 0 < (argument : ℝ) + p := by positivity
    dsimp only [z]
    rw [Nat.cast_sub hp, Nat.cast_add]
    have heq : 1 - ((argument : ℝ) - p) / ((argument : ℝ) + p) ≠ 0 := by
      apply ne_of_gt
      apply sub_pos.mpr
      apply (div_lt_iff₀ hsum).2
      linarith
    field_simp [hsum.ne', hpR.ne', heq]
    ring
  rw [hfrac] at happ
  have htwo :
      ((seriesLogBounds 1 3).1 : ℝ) ≤ T * Real.log 2 ∧
        T * Real.log 2 ≤ ((seriesLogBounds 1 3).2 : ℝ) := by
    have ht := seriesLogBounds_sound 1 3 (by decide) (by decide)
    have hz : (1 + ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) /
        (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
    simpa only [hz] using ht
  have hcompose : Real.log ((argument : ℝ) / p) + (k : ℝ) * Real.log 2 =
      Real.log (argument : ℝ) := by
    rw [Real.log_div haR.ne' hpR.ne']
    have hpow : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
      simpa only [p, Nat.cast_pow, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) k
    rw [hpow, sub_add_cancel]
  let lower := (seriesLogBounds (argument - p) (argument + p)).1 +
    k * (seriesLogBounds 1 3).1
  let upper := (seriesLogBounds (argument - p) (argument + p)).2 +
    k * (seriesLogBounds 1 3).2
  have hlower : (lower : ℝ) ≤ T * Real.log argument := by
    have ht := mul_le_mul_of_nonneg_left htwo.1 (show 0 ≤ (k : ℝ) by positivity)
    dsimp only [lower]
    push_cast
    nlinarith only [happ.1, ht, congrArg (fun r : ℝ => T * r) hcompose]
  have hupper : T * Real.log argument ≤ (upper : ℝ) := by
    have ht := mul_le_mul_of_nonneg_left htwo.2 (show 0 ≤ (k : ℝ) by positivity)
    dsimp only [upper]
    push_cast
    nlinarith only [happ.2, ht, congrArg (fun r : ℝ => T * r) hcompose]
  have hscale : T = (scaleRatio : ℝ) * (certificateLogScale : ℝ) := by
    norm_num [seriesScale, scaleRatio, certificateLogScale]
  have hratio : 0 < (scaleRatio : ℝ) := by norm_num [scaleRatio]
  change ((lower / scaleRatio : ℕ) : ℝ) ≤ (certificateLogScale : ℝ) * Real.log argument ∧
    (certificateLogScale : ℝ) * Real.log argument ≤ (ceilDiv upper scaleRatio : ℝ)
  constructor
  · refine (Nat.cast_div_le (α := ℝ)).trans ((div_le_iff₀ hratio).2 ?_)
    simpa only [hscale, mul_assoc, mul_comm, mul_left_comm] using hlower
  · refine le_trans ((le_div_iff₀ hratio).2 ?_)
      (le_ceilDiv upper scaleRatio (by exact_mod_cast hratio))
    simpa only [hscale, mul_assoc, mul_comm, mul_left_comm] using hupper

/-- A version of the checker guarantee with unscaled real logarithms. -/
theorem fixedPointLog_enclosure (argument : ℕ) (ha : 0 < argument) :
    ((fixedPointLog argument).1 : ℝ) / certificateLogScale ≤ Real.log argument ∧
      Real.log argument ≤ ((fixedPointLog argument).2 : ℝ) / certificateLogScale := by
  have hs : 0 < (certificateLogScale : ℝ) := by norm_num [certificateLogScale]
  have h := fixedPointLog_sound argument ha
  exact ⟨(div_le_iff₀ hs).2 (by rw [mul_comm]; exact h.1),
    (le_div_iff₀ hs).2 (by rw [mul_comm]; exact h.2)⟩

/-- Integer bounds for a positive rational argument, allowing negative logarithms. -/
def fixedPointLogRatio (numerator denominator : ℕ) : ℤ × ℤ :=
  let x := fixedPointLog numerator
  let y := fixedPointLog denominator
  ((x.1 : ℤ) - y.2, (x.2 : ℤ) - y.1)

theorem fixedPointLogRatio_sound (numerator denominator : ℕ)
    (hn : 0 < numerator) (hd : 0 < denominator) :
    ((fixedPointLogRatio numerator denominator).1 : ℝ) ≤
      (certificateLogScale : ℝ) * Real.log ((numerator : ℝ) / denominator) ∧
    (certificateLogScale : ℝ) * Real.log ((numerator : ℝ) / denominator) ≤
      ((fixedPointLogRatio numerator denominator).2 : ℝ) := by
  have hnR : 0 < (numerator : ℝ) := by exact_mod_cast hn
  have hdR : 0 < (denominator : ℝ) := by exact_mod_cast hd
  rw [Real.log_div hnR.ne' hdR.ne', mul_sub]
  simp only [fixedPointLogRatio, Int.cast_sub, Int.cast_natCast]
  exact ⟨sub_le_sub (fixedPointLog_sound numerator hn).1 (fixedPointLog_sound denominator hd).2,
    sub_le_sub (fixedPointLog_sound numerator hn).2 (fixedPointLog_sound denominator hd).1⟩

end QEDE060
