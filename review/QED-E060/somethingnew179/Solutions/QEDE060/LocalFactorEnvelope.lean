import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Solutions.QEDE060.FactorTangent

/-!
# A concave upper bound on a factor at fixed reference weights

A positive shift in the input lets the same bound apply along the boundary
of a fibre. At a positive mean the shift may be sent to zero.
-/

open Finset

namespace QEDE060

noncomputable def regularizedFactorEnvelope (w : Fin 4 → ℝ) (ε : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  Real.log (partition fun i => Real.sqrt ((v i + ε) / w i)) +
    (1 / 2 : ℝ) * ∑ i, v i * Real.log (w i)

theorem logFactor_le_regularizedEnvelope {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ε : ℝ} (hε : 0 < ε) {p : FactorSpectrum → ℝ} (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1) :
    logFactor p ≤ regularizedFactorEnvelope w ε (factorEdgeMass p) := by
  let v := factorEdgeMass p
  let x (i : Fin 4) := Real.sqrt ((v i + ε) / w i)
  have hv : ∀ i, 0 ≤ v i := factorEdgeMass_nonneg hp
  have hvε (i : Fin 4) : 0 < v i + ε := add_pos_of_nonneg_of_pos (hv i) hε
  have hx (i : Fin 4) : 0 < x i := Real.sqrt_pos.2 (div_pos (hvε i) (hw i))
  have hEntropy := entropy_le_log_partition p factorSpectrumWeight spectrumCount x hp hp₁
    factorSpectrumWeight_pos hx
  rw [tiltPartition_eq_partition] at hEntropy
  change weightedEntropy p factorSpectrumWeight ≤ Real.log (partition x) -
    ∑ i, v i * Real.log (x i) at hEntropy
  have hterm (i : Fin 4) :
      (1 / 2 : ℝ) * (v i * Real.log (v i)) - v i * Real.log (x i) ≤
        (1 / 2 : ℝ) * (v i * Real.log (w i)) := by
    by_cases hz : v i = 0
    · simp [hz]
    have hpos : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hz)
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (le_add_of_nonneg_right hε.le)) (hv i)
    have hlog : Real.log (x i) = (Real.log (v i + ε) - Real.log (w i)) / 2 := by
      change Real.log (Real.sqrt ((v i + ε) / w i)) = _
      rw [Real.log_sqrt (div_nonneg (hvε i).le (hw i).le), Real.log_div (hvε i).ne' (hw i).ne']
    rw [hlog]
    linarith only [h]
  calc
    logFactor p ≤ Real.log (partition x) + ∑ i,
        ((1 / 2 : ℝ) * (v i * Real.log (v i)) - v i * Real.log (x i)) := by
      simp only [logFactor, sum_sub_distrib, ← mul_sum]
      linarith only [hEntropy]
    _ ≤ Real.log (partition x) + ∑ i, (1 / 2 : ℝ) * (v i * Real.log (w i)) :=
      add_le_add_right (sum_le_sum fun i _ => hterm i) _
    _ = _ := by rw [← mul_sum]; rfl

theorem logSquareRootPartition_concaveOn :
    ConcaveOn ℝ factorPositiveOrthant (fun z => Real.log (partition fun i => Real.sqrt (z i))) := by
  have hpos {z : Fin 4 → ℝ} (hz : z ∈ factorPositiveOrthant) :
      0 < partition (fun i => Real.sqrt (z i)) :=
    factorPartition_pos _ (fun i => Real.sqrt_pos.2 (hz i))
  have hsub : squareRootPartition '' factorPositiveOrthant ⊆ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact Real.rpow_pos_of_pos (hpos hz) _
  have hc := squareRootPartition_concaveOn covarianceCertificateChecks_true
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmx : a • x + b • y ∈ factorPositiveOrthant := hc.1 hx hy ha hb hab
  have hsqx : 0 < squareRootPartition x := hsub ⟨x, hx, rfl⟩
  have hsqy : 0 < squareRootPartition y := hsub ⟨y, hy, rfl⟩
  have hsq : 0 < a • squareRootPartition x + b • squareRootPartition y :=
    convex_Ioi (0 : ℝ) hsqx hsqy ha hb hab
  have hlogs := (strictConcaveOn_log_Ioi.concaveOn.2 hsqx hsqy ha hb hab).trans
    (Real.log_le_log hsq (hc.2 hx hy ha hb hab))
  have hs (z : Fin 4 → ℝ) (hz : z ∈ factorPositiveOrthant) :
      Real.log (squareRootPartition z) =
        (2 / 5 : ℝ) * Real.log (partition fun i => Real.sqrt (z i)) := by
    exact Real.log_rpow (hpos hz) _
  rw [hs x hx, hs y hy, hs _ hmx] at hlogs
  simp only [smul_eq_mul] at hlogs ⊢
  linarith only [hlogs]

theorem regularizedFactorEnvelope_concaveOn {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ {v : Fin 4 → ℝ | ∀ i, 0 ≤ v i} (regularizedFactorEnvelope w ε) := by
  let shift (v : Fin 4 → ℝ) (i : Fin 4) := (v i + ε) / w i
  have hshift (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) : shift v ∈ factorPositiveOrthant :=
    fun i => div_pos (add_pos_of_nonneg_of_pos (hv i) hε) (hw i)
  have hconvex : Convex ℝ {v : Fin 4 → ℝ | ∀ i, 0 ≤ v i} := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  refine ⟨hconvex, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmix : shift (a • x + b • y) = a • shift x + b • shift y := by
    funext i
    change (a * x i + b * y i + ε) / w i =
      a * ((x i + ε) / w i) + b * ((y i + ε) / w i)
    calc
      _ = (a * x i + b * y i + (a + b) * ε) / w i := by rw [hab, one_mul]
      _ = _ := by ring
  have h := logSquareRootPartition_concaveOn.2 (hshift x hx) (hshift y hy) ha hb hab
  rw [← hmix] at h
  change a • Real.log (partition fun i => Real.sqrt (shift x i)) +
    b • Real.log (partition fun i => Real.sqrt (shift y i)) ≤
      Real.log (partition fun i => Real.sqrt (shift (a • x + b • y) i)) at h
  change a • (Real.log (partition fun i => Real.sqrt (shift x i)) +
      (1 / 2 : ℝ) * ∑ i, x i * Real.log (w i)) +
    b • (Real.log (partition fun i => Real.sqrt (shift y i)) +
      (1 / 2 : ℝ) * ∑ i, y i * Real.log (w i)) ≤
    Real.log (partition fun i => Real.sqrt (shift (a • x + b • y) i)) +
      (1 / 2 : ℝ) * ∑ i, (a • x + b • y) i * Real.log (w i)
  have hlin : (∑ i, (a • x + b • y) i * Real.log (w i)) =
      a * (∑ i, x i * Real.log (w i)) + b * (∑ i, y i * Real.log (w i)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [hlin]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h]

theorem partition_continuous : Continuous partition := by
  have h : Continuous (tiltPartition factorSpectrumWeight spectrumCount) := by
    unfold tiltPartition tiltWeight
    exact continuous_finsetSum _ (fun s _ => continuous_const.mul
      (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow (spectrumCount s i))))
  simpa only [show tiltPartition factorSpectrumWeight spectrumCount = partition from
    funext tiltPartition_eq_partition] using h

theorem regularizedFactorEnvelope_continuousAt_zero {w v : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) :
    ContinuousAt (fun ε => regularizedFactorEnvelope w ε v) 0 := by
  let x (ε : ℝ) (i : Fin 4) := Real.sqrt ((v i + ε) / w i)
  have hcont : Continuous x := by
    exact continuous_pi fun i => Real.continuous_sqrt.comp
      ((continuous_const.add continuous_id).div_const (w i))
  have hx : x 0 ∈ factorPositiveOrthant := by
    intro i
    simp only [x, add_zero, Real.sqrt_pos]
    exact div_pos (hv i) (hw i)
  have hp := factorPartition_pos (x 0) hx
  exact ((partition_continuous.comp hcont).continuousAt.log hp.ne').add continuousAt_const

theorem regularizedFactorEnvelope_zero_at_reference {x v : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i) :
    regularizedFactorEnvelope (fun i => v i / (x i) ^ 2) 0 v =
      Real.log (partition x) - (∑ i, v i * Real.log (x i)) +
        (1 / 2 : ℝ) * ∑ i, v i * Real.log (v i) := by
  have href : (fun i => Real.sqrt ((v i + 0) / (v i / (x i) ^ 2))) = x := by
    funext i
    rw [add_zero, show v i / (v i / x i ^ 2) = x i ^ 2 by field_simp [(hv i).ne', (hx i).ne'],
      Real.sqrt_sq (hx i).le]
  unfold regularizedFactorEnvelope
  rw [href]
  simp_rw [Real.log_div (hv _).ne' (pow_pos (hx _) _).ne', Real.log_pow]
  simp only [Nat.cast_ofNat, mul_sub, ← mul_assoc, sum_sub_distrib]
  have hsum : (∑ i, v i * 2 * Real.log (x i)) = 2 * ∑ i, v i * Real.log (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

abbrev FactorRows := ColourPair → Fin 4 → ℝ

noncomputable def spectralFactorRows (d : SpectralArray) : FactorRows :=
  fun p => factorEdgeMass (d p)

noncomputable def regularizedRowsEnvelope (n : Overlap) (w : FactorRows) (ε : ℝ)
    (m : FactorRows) : ℝ :=
  ∑ p, (n p * regularizedFactorEnvelope (w p) ε (fun i => m p i / n p) +
    (3 / 2 : ℝ) * (n p * Real.log (n p)))

theorem regularizedRowsEnvelope_concaveOn {n : Overlap} (hn : ∀ p, 0 < n p)
    {w : FactorRows} (hw : ∀ p i, 0 < w p i) {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ {m : FactorRows | ∀ p i, 0 ≤ m p i} (regularizedRowsEnvelope n w ε) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _ p i
    exact add_nonneg (mul_nonneg ha (hx p i)) (mul_nonneg hb (hy p i))
  · intro x hx y hy a b ha hb hab
    simp only [regularizedRowsEnvelope, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    let ξ := fun i => x p i / n p
    let υ := fun i => y p i / n p
    have hmix : (fun i => (a • x + b • y) p i / n p) = a • ξ + b • υ := by
      funext i
      simp only [ξ, υ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmix]
    have h := (regularizedFactorEnvelope_concaveOn (hw p) hε).2
      (show ∀ i, 0 ≤ ξ i from fun i => div_nonneg (hx p i) (hn p).le)
      (show ∀ i, 0 ≤ υ i from fun i => div_nonneg (hy p i) (hn p).le) ha hb hab
    have h' := mul_le_mul_of_nonneg_left h (hn p).le
    simp only [smul_eq_mul] at h'
    linear_combination h' + ((3 / 2 : ℝ) * (n p * Real.log (n p))) * hab

theorem regularizedRowsEnvelope_continuousAt_zero {n : Overlap} (hn : ∀ p, 0 < n p)
    {w m : FactorRows} (hw : ∀ p i, 0 < w p i) (hm : ∀ p i, 0 < m p i) :
    ContinuousAt (fun ε => regularizedRowsEnvelope n w ε m) 0 := by
  unfold regularizedRowsEnvelope
  exact tendsto_finsetSum _ fun p _ => ((continuousAt_const.mul
    (regularizedFactorEnvelope_continuousAt_zero (hw p) (fun i => div_pos (hm p i) (hn p)))).add
    continuousAt_const).tendsto

theorem logSpectralObjective_le_regularizedRowsEnvelope {n : Overlap} (hn : ∀ p, 0 < n p)
    {d : SpectralArray} (hd : IsSpectralArray d n) {w : FactorRows} (hw : ∀ p i, 0 < w p i)
    {ε : ℝ} (hε : 0 < ε) :
    logSpectralObjective d ≤ regularizedRowsEnvelope n w ε (spectralFactorRows d) := by
  apply sum_le_sum
  intro p _
  let prob (s : FactorSpectrum) := d p s / n p
  have hprob (s : FactorSpectrum) : 0 ≤ prob s := div_nonneg (hd.nonnegative p s) (hn p).le
  have hprob₁ : ∑ s, prob s = 1 := by
    simp only [prob, div_eq_mul_inv, ← sum_mul, hd.overlap_sum, mul_inv_cancel₀ (hn p).ne']
  have hscale : d p = fun s => n p * prob s := by
    funext s
    exact (mul_div_cancel₀ (d p s) (hn p).ne').symm
  have hEdge : (fun i => factorEdgeMass (d p) i / n p) = factorEdgeMass prob := by
    funext i
    have h := congrArg (fun r => factorEdgeMass r i) hscale
    change factorEdgeMass (d p) i = factorEdgeMass (fun s => n p * prob s) i at h
    rw [factorEdgeMass_scale] at h
    rw [h, mul_div_cancel_left₀ _ (hn p).ne']
  change logFactor (d p) ≤ n p * regularizedFactorEnvelope (w p) ε
    (fun i => factorEdgeMass (d p) i / n p) + _
  rw [hEdge]
  calc
    _ = logFactor prob * n p + (3 / 2 : ℝ) * (n p * Real.log (n p)) :=
      (congrArg logFactor hscale).trans (logFactor_scale (n p) (hn p).ne' prob hprob₁)
    _ ≤ _ := by
      rw [mul_comm (logFactor prob)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (logFactor_le_regularizedEnvelope (hw p) hε hprob hprob₁) (hn p).le) _

theorem regularizedRowsEnvelope_zero_at_reference {n : Overlap} (hn : ∀ p, 0 < n p)
    {x m : FactorRows} (hx : ∀ p i, 0 < x p i) (hm : ∀ p i, 0 < m p i) :
    let v := fun p i => m p i / n p
    regularizedRowsEnvelope n (fun p i => v p i / (x p i) ^ 2) 0 m =
      ∑ p, (n p * (Real.log (partition (x p)) - (∑ i, v p i * Real.log (x p i)) +
        (1 / 2 : ℝ) * ∑ i, v p i * Real.log (v p i)) + (3 / 2 : ℝ) * (n p * Real.log (n p))) := by
  dsimp only [regularizedRowsEnvelope]
  apply sum_congr rfl
  intro p _
  rw [regularizedFactorEnvelope_zero_at_reference (hx p) (fun i => div_pos (hm p i) (hn p))]

private theorem regularizedRowsEnvelope_lt_for_some_shift {n : Overlap} (hn : ∀ p, 0 < n p)
    {w m : FactorRows} (hw : ∀ p i, 0 < w p i) (hm : ∀ p i, 0 < m p i) {c : ℝ}
    (hval : regularizedRowsEnvelope n w 0 m < c) :
    ∃ ε > 0, regularizedRowsEnvelope n w ε m < c := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((regularizedRowsEnvelope_continuousAt_zero hn hw hm).eventually_lt continuousAt_const hval)
  have hr₂ : 0 < r / 2 := by positivity
  refine ⟨r / 2, hr₂, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr₂]
  linarith

theorem logSpectralObjective_le_rowsEnvelope_zero {n : Overlap} (hn : ∀ p, 0 < n p)
    {d : SpectralArray} (hd : IsSpectralArray d n) {w : FactorRows} (hw : ∀ p i, 0 < w p i)
    (hm : ∀ p i, 0 < spectralFactorRows d p i) :
    logSpectralObjective d ≤ regularizedRowsEnvelope n w 0 (spectralFactorRows d) := by
  by_contra! hval
  obtain ⟨ε, hε, hbound⟩ := regularizedRowsEnvelope_lt_for_some_shift hn hw hm hval
  exact (not_lt_of_ge (logSpectralObjective_le_regularizedRowsEnvelope hn hd hw hε)) hbound

/-- A bound at a positive point on a segment excludes the other endpoint. -/
theorem logSpectralObjective_lt_of_rowsEnvelope_segment {n : Overlap} (hn : ∀ p, 0 < n p)
    {d₀ d₁ : SpectralArray} (hd₀ : IsSpectralArray d₀ n) (hd₁ : IsSpectralArray d₁ n)
    {w : FactorRows} (hw : ∀ p i, 0 < w p i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hm : ∀ p i, 0 < (a • spectralFactorRows d₀ + b • spectralFactorRows d₁) p i)
    (hval : regularizedRowsEnvelope n w 0 (a • spectralFactorRows d₀ + b • spectralFactorRows d₁) <
      logSpectralObjective d₀) : logSpectralObjective d₁ < logSpectralObjective d₀ := by
  obtain ⟨ε, hε, hbound⟩ := regularizedRowsEnvelope_lt_for_some_shift hn hw hm hval
  have hm₀ (p : ColourPair) (i : Fin 4) : 0 ≤ spectralFactorRows d₀ p i :=
    factorEdgeMass_nonneg (hd₀.nonnegative p) i
  have hm₁ (p : ColourPair) (i : Fin 4) : 0 ≤ spectralFactorRows d₁ p i :=
    factorEdgeMass_nonneg (hd₁.nonnegative p) i
  have hjensen := (regularizedRowsEnvelope_concaveOn hn hw hε).2 hm₀ hm₁ ha hb hs
  have h₀ := logSpectralObjective_le_regularizedRowsEnvelope hn hd₀ hw hε
  have h₁ := logSpectralObjective_le_regularizedRowsEnvelope hn hd₁ hw hε
  by_contra! hle
  have hlow : logSpectralObjective d₀ ≤
      regularizedRowsEnvelope n w ε (a • spectralFactorRows d₀ + b • spectralFactorRows d₁) := calc
    _ = a * logSpectralObjective d₀ + b * logSpectralObjective d₀ := by
      rw [← add_mul, hs, one_mul]
    _ ≤ a * regularizedRowsEnvelope n w ε (spectralFactorRows d₀) +
        b * regularizedRowsEnvelope n w ε (spectralFactorRows d₁) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left (hle.trans h₁) hb)
    _ ≤ _ := hjensen
  exact (not_lt_of_ge hlow) hbound

end QEDE060
