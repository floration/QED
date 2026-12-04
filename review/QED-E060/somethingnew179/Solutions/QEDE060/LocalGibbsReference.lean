import Solutions.QEDE060.LocalEdgeLaw

/-!
# Gibbs and entropy formulas for the local reference
-/

open Finset
open QEDE060.LocalSpectrumLaw

namespace QEDE060

noncomputable def localReference (δ : RowVector) (i : Fin 4) : ℝ := Real.exp (parameter δ i)

theorem localReference_pos (δ : RowVector) (i : Fin 4) : 0 < localReference δ i :=
  Real.exp_pos _

private theorem spectrumWeight_eq_uniformLaw (s : SpectrumIndex) :
    factorSpectrumWeight (spectrumIndexEquiv s) = 900 * uniformLaw s := by
  rw [uniformLaw_eq_probability, uniformSpectrumProbability]
  ring

private noncomputable def baseScore (δ : RowVector) : ℝ := ∑ i, (5 / 4 : ℝ) * parameter δ i

private theorem partition_localReference (δ : RowVector) :
    partition (localReference δ) =
      900 * Real.exp (baseScore δ) * ∑ s, uniformLaw s * Real.exp (score δ s) := by
  rw [← tiltPartition_eq_partition, tiltPartition,
    ← spectrumIndexEquiv.sum_comp (tiltWeight factorSpectrumWeight spectrumCount (localReference δ)),
    mul_sum]
  apply sum_congr rfl
  intro s _
  have hscore : (∑ i, (spectrumCount (spectrumIndexEquiv s) i : ℝ) * parameter δ i) =
      baseScore δ + score δ s := by
    simp only [baseScore, score, centeredSpectrum_eq_count, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [tiltWeight, spectrumWeight_eq_uniformLaw]
  simp only [localReference, ← Real.exp_nat_mul, ← Real.exp_sum]
  rw [hscore, Real.exp_add]
  ring

theorem gibbsReference_row_bound (δ : RowVector) (hs : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    Real.log (partition (localReference δ)) -
      (∑ i, ((5 / 4 : ℝ) + δ i) * Real.log (localReference δ i)) ≤
      Real.log 900 - (99 / 199 : ℝ) * inverseQuadratic δ := by
  have hscore : (∑ i, ((5 / 4 : ℝ) + δ i) * Real.log (localReference δ i)) =
      baseScore δ + inverseQuadratic δ := by
    simp only [localReference, Real.log_exp, add_mul, sum_add_distrib, baseScore, inverseQuadratic]
  have hpos : 0 < ∑ s, uniformLaw s * Real.exp (score δ s) := by
    refine sum_pos (fun s _ => mul_pos (uniformLaw_pos s) (Real.exp_pos _)) ?_
    exact ⟨⟨0, by decide⟩, mem_univ _⟩
  rw [hscore, partition_localReference,
    Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' hpos.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith only [gibbs_loss δ hs hδ]

theorem affineLaw_weightedEntropy_lower (δ : RowVector) (hs : ∑ i, δ i = 0)
    (hδ : ∀ i, |δ i| ≤ (1 / 2500 : ℝ)) :
    Real.log 900 - (100 / 199 : ℝ) * inverseQuadratic δ ≤
      weightedEntropy (fun s => affineLaw δ (spectrumIndexEquiv.symm s)) factorSpectrumWeight := by
  have hcost := affineLaw_entropy_cost δ hs hδ
  have hrew : weightedEntropy (fun s => affineLaw δ (spectrumIndexEquiv.symm s)) factorSpectrumWeight =
      Real.log 900 - (∑ s, affineLaw δ s * Real.log (affineLaw δ s / uniformLaw s)) := by
    unfold weightedEntropy
    rw [← spectrumIndexEquiv.sum_comp (fun s => affineLaw δ (spectrumIndexEquiv.symm s) *
      (Real.log (factorSpectrumWeight s) - Real.log (affineLaw δ (spectrumIndexEquiv.symm s))))]
    simp only [Equiv.symm_apply_apply, spectrumWeight_eq_uniformLaw]
    have hterm (s : SpectrumIndex) :
        affineLaw δ s * (Real.log (900 * uniformLaw s) - Real.log (affineLaw δ s)) =
          affineLaw δ s * Real.log 900 - affineLaw δ s * Real.log (affineLaw δ s / uniformLaw s) := by
      rw [Real.log_mul (by norm_num) (uniformLaw_pos s).ne',
        Real.log_div (affineLaw_pos δ hδ s).ne' (uniformLaw_pos s).ne']
      ring
    simp_rw [hterm]
    rw [sum_sub_distrib, ← sum_mul, affineLaw_sum, one_mul]
  rw [hrew]
  linarith only [hcost]

end QEDE060
