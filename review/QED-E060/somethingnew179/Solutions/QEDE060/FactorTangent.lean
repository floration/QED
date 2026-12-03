import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Solutions.QEDE060.FactorConcavity
import Solutions.QEDE060.OverlapObjective

/-!
# Turning a partition tangent into an entropy bound

Perturbing the chosen reference by a positive parameter also bounds factors
whose expected spectrum counts have zero coordinates.
-/

open Finset

namespace QEDE060

theorem logFactor_le_of_partition_tangent {x μ : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) (hμ : ∀ i, 0 < μ i)
    (htangent : ∀ y : Fin 4 → ℝ, (∀ i, 0 < y i) →
      partition y ≤ partition x * (∑ i, (μ i / 5) * (y i / x i) ^ 2) ^ (5 / 2 : ℝ))
    {p : FactorSpectrum → ℝ} (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1) :
    logFactor p ≤ Real.log (partition x) +
      ∑ i, factorEdgeMass p i * (Real.log (μ i) / 2 - Real.log (x i)) := by
  let v := factorEdgeMass p
  have hv : ∀ i, 0 ≤ v i := factorEdgeMass_nonneg hp
  have hv₁ : ∑ i, v i = 5 := by rw [factorEdgeMass_sum, hp₁, mul_one]
  have hpx : 0 < partition x := by
    rw [← tiltPartition_eq_partition]
    exact tiltPartition_pos factorSpectrumWeight_pos spectrumCount hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  let y (i : Fin 4) := x i * Real.sqrt ((v i + δ) / μ i)
  have hvδ (i : Fin 4) : 0 < v i + δ := add_pos_of_nonneg_of_pos (hv i) hδ
  have hsqrt (i : Fin 4) : 0 < Real.sqrt ((v i + δ) / μ i) :=
    Real.sqrt_pos.2 (div_pos (hvδ i) (hμ i))
  have hy (i : Fin 4) : 0 < y i := mul_pos (hx i) (hsqrt i)
  have hpy : 0 < partition y := by
    rw [← tiltPartition_eq_partition]
    exact tiltPartition_pos factorSpectrumWeight_pos spectrumCount hy
  have hquot (i : Fin 4) : y i / x i = Real.sqrt ((v i + δ) / μ i) := by
    exact mul_div_cancel_left₀ _ (hx i).ne'
  have hsum : (∑ i, (μ i / 5) * (y i / x i) ^ 2) = 1 + 4 * δ / 5 := by
    calc
      _ = ∑ i, (v i + δ) / 5 := by
        apply sum_congr rfl
        intro i _
        rw [hquot, Real.sq_sqrt (div_nonneg (hvδ i).le (hμ i).le)]
        field_simp [(hμ i).ne']
      _ = _ := by
        simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, hv₁, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  have hbase : 0 < 1 + 4 * δ / 5 := by positivity
  have hlogPartition : Real.log (partition y) ≤ Real.log (partition x) + 2 * δ := by
    have h := Real.log_le_log hpy (htangent y hy)
    rw [hsum, Real.log_mul hpx.ne' (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase] at h
    have hlog := Real.log_le_sub_one_of_pos hbase
    linarith only [h, hlog]
  have hlogy (i : Fin 4) : Real.log (y i) =
      Real.log (x i) + (Real.log (v i + δ) - Real.log (μ i)) / 2 := by
    change Real.log (x i * Real.sqrt ((v i + δ) / μ i)) = _
    rw [Real.log_mul (hx i).ne' (hsqrt i).ne', Real.log_sqrt (div_nonneg (hvδ i).le (hμ i).le),
      Real.log_div (hvδ i).ne' (hμ i).ne']
  have hterm (i : Fin 4) :
      (1 / 2 : ℝ) * (v i * Real.log (v i)) - v i * Real.log (y i) ≤
        v i * (Real.log (μ i) / 2 - Real.log (x i)) := by
    by_cases hz : v i = 0
    · simp [hz]
    have hpos : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hz)
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (le_add_of_nonneg_right hδ.le)) (hv i)
    rw [hlogy]
    linarith only [h]
  have hGibbs := entropy_le_log_partition p factorSpectrumWeight spectrumCount y hp hp₁
    factorSpectrumWeight_pos hy
  rw [tiltPartition_eq_partition] at hGibbs
  change weightedEntropy p factorSpectrumWeight ≤ Real.log (partition y) -
    ∑ i, v i * Real.log (y i) at hGibbs
  calc
    logFactor p ≤ Real.log (partition y) + ∑ i,
        ((1 / 2 : ℝ) * (v i * Real.log (v i)) - v i * Real.log (y i)) := by
      simp only [logFactor, sum_sub_distrib, ← mul_sum]
      linarith only [hGibbs]
    _ ≤ Real.log (partition x) + 2 * δ + ∑ i,
        v i * (Real.log (μ i) / 2 - Real.log (x i)) :=
      add_le_add hlogPartition (sum_le_sum fun i _ => hterm i)
    _ = _ := by dsimp [δ]; ring

/-- A tangent inequality for probability distributions also bounds factors of any mass. -/
theorem logFactor_le_of_normalized_bound {d : FactorSpectrum → ℝ} {n a : ℝ} {b : Fin 4 → ℝ}
    (hd : ∀ s, 0 ≤ d s) (hn : ∑ s, d s = n)
    (hbound : ∀ p : FactorSpectrum → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
      logFactor p ≤ a + ∑ i, factorEdgeMass p i * b i) :
    logFactor d ≤ n * a + (∑ i, factorEdgeMass d i * b i) + (3 / 2 : ℝ) * (n * Real.log n) := by
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg (fun s _ => hd s)
  by_cases hn' : n = 0
  · have hzero : d = fun _ => 0 := by
      funext s
      have h := single_le_sum (f := d) (fun u _ => hd u) (mem_univ s)
      rw [hn, hn'] at h
      exact le_antisymm h (hd s)
    simp [hzero, hn', logFactor, weightedEntropy, factorEdgeMass]
  · have hnPos : 0 < n := lt_of_le_of_ne hn₀ (Ne.symm hn')
    let p (s : FactorSpectrum) := d s / n
    have hp : ∀ s, 0 ≤ p s := fun s => div_nonneg (hd s) hn₀
    have hp₁ : ∑ s, p s = 1 := by
      simp only [p, div_eq_mul_inv, ← sum_mul, hn, mul_inv_cancel₀ hn']
    have heq : d = fun s => n * p s := by
      funext s
      exact (mul_div_cancel₀ (d s) hn').symm
    rw [heq, logFactor_scale n hn' p hp₁]
    simp only [factorEdgeMass_scale, mul_assoc, ← mul_sum]
    have h := mul_le_mul_of_nonneg_left (hbound p hp hp₁) hnPos.le
    linarith only [h, mul_add n a (∑ i, factorEdgeMass p i * b i), mul_comm n (logFactor p)]

/-- A tangent grid passing its integer checks bounds every feasible spectral array. -/
theorem TangentGrid.logSpectralObjective_le (g : TangentGrid) (hg : g.edgeCheck = true)
    {d : SpectralArray} {n : Overlap} (hd : IsSpectralArray d n) :
    logSpectralObjective d ≤ overlapEnvelope g.realCoefficients n := by
  have hn (p : ColourPair) : 0 ≤ n p := by
    rw [← hd.overlap_sum p]
    exact sum_nonneg fun s _ => hd.nonnegative p s
  apply g.envelope_of_edgeCheck hg (spectralEdgeMass d) n (fun p => logFactor (d p)) hn
    (spectralEdgeMass_nonneg hd) hd.edge_symmetric hd.edge_sum
    (fun p q => spectralEdgeMass_allowed (d := d))
  intro p
  simp_rw [spectralEdgeMass_neighbour, g.logPartition_eq p, TangentGrid.factorSlope_eq hg p]
  apply logFactor_le_of_normalized_bound (hd.nonnegative p) (hd.overlap_sum p)
  intro u hu hu₁
  let x (i : Fin 4) : ℝ := g.x p i
  let μ (i : Fin 4) : ℝ := firstMoment x i / partition x
  have hx : x ∈ factorPositiveOrthant := by
    intro i
    change (0 : ℝ) < (g.x p i : ℝ)
    exact_mod_cast g.reference_pos hg p i
  have hμ (i : Fin 4) : 0 < μ i :=
    div_pos (factorFirstMoment_pos x hx i) (factorPartition_pos x hx)
  have ht (y : Fin 4 → ℝ) (hy : ∀ i, 0 < y i) :
      partition y ≤ partition x * (∑ i, (μ i / 5) * (y i / x i) ^ 2) ^ (5 / 2 : ℝ) := by
    simpa only [μ, div_div, mul_comm (partition x) 5] using
      partition_tangent_bound covarianceCertificateChecks_true x y hx hy
  simpa only [μ, x, div_eq_mul_inv, one_mul, mul_comm (Real.log _)] using
    logFactor_le_of_partition_tangent hx hμ ht hu hu₁

end QEDE060
