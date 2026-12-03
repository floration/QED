import Solutions.QEDE060.MarkedConfigurationMoments

/-!
# Small-subgraph conditioning in the marked experiment

The ordinary and tilted cycle cells pull back exactly through the map
forgetting the marks. Spectrum concentration gives the same normalized
second moment and hence the same failure estimate on simple pairings.
-/

open Filter Finset OpenProblems.QEDE060
open scoped Topology
open MarkedEdgeSampling

namespace OpenProblems.QEDE060.MarkedConfiguration

open _root_.QEDE060 _root_.QEDE060.DoubleRainbow

private theorem laplace_pos : 0 < SecondMomentConstants.laplaceConstant := by
  have hd : 0 < ActualSpectralHessian.H.det := by rw [ActualSpectralHessian.H_det]; positivity
  unfold SecondMomentConstants.laplaceConstant SecondMomentConstants.uniformAmplitude
  positivity

private theorem mean_normalizedMarked_sq {m j : ℕ} (hm : 0 < m) (a b : Fin j → Fin 3) :
    (experiment hm j).mean (fun z => (normalizedMarked hm a b z)^2) =
      (experiment hm j).mean (fun z => (markedCount a b z : ℝ)^2) /
        ((1 / 3 : ℝ)^j * SecondMomentConstants.firstMoment m)^2 := by
  unfold FiniteExperiment.mean normalizedMarked
  simp only [div_pow, sum_div, mul_div_assoc]

private theorem marked_to_unmarked_histogram_ratio {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {j : ℕ}
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    Tendsto (fun m => markedScaledHistogramSum a b m / SecondMomentConstants.scaledHistogramSum m)
      atTop (𝓝 ((1 / 9 : ℝ)^j)) := by
  have h := (tendsto_markedScaledHistogramSum_of_cover hcover a b hab).div
    (tendsto_scaledHistogramSum_of_cover hcover) laplace_pos.ne'
  rw [mul_div_cancel_right₀ _ laplace_pos.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (6*m : ℕ) := by positivity
  exact mul_div_mul_left _ _ (pow_ne_zero _ hN.ne')

/-- The factor ((1/9)^j) in the second moment cancels the square of the
factor ((1/3)^j) in the first moment. -/
theorem tendsto_marked_normalized_square_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {j : ℕ}
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    Tendsto (fun k : ℕ => (experiment (Nat.succ_pos k) j).mean
      (fun z => (normalizedMarked (Nat.succ_pos k) a b z)^2))
      atTop (𝓝 (Real.exp cycleCorrectionSum)) := by
  let q := (1 / 9 : ℝ)^j
  have hq : 0 < q := by unfold q; positivity
  have hqeq : ((1 / 3 : ℝ)^j)^2 = q := by
    rw [pow_right_comm, show (1 / 3 : ℝ)^2 = 1 / 9 by norm_num]
  have hU := tendsto_scaledHistogramSum_of_cover hcover
  have hNonzero : ∀ᶠ m in atTop, SecondMomentConstants.scaledHistogramSum m ≠ 0 := by
    filter_upwards [(tendsto_order.1 hU).1 0 laplace_pos] with m hm
    intro hz
    rw [hz,mul_zero] at hm
    exact lt_irrefl _ hm
  have hlim := ((marked_to_unmarked_histogram_ratio hcover a b hab).mul
    (tendsto_normalized_secondMoment_of_cover hcover)).div_const q
  change Tendsto _ atTop (𝓝 (q * Real.exp cycleCorrectionSum / q)) at hlim
  rw [mul_div_cancel_left₀ _ hq.ne'] at hlim
  have hs := tendsto_add_atTop_nat 1
  apply (hlim.comp hs).congr'
  filter_upwards [hs.eventually hNonzero] with k hk
  change SecondMomentConstants.scaledHistogramSum (k+1) ≠ 0 at hk
  rw [mean_normalizedMarked_sq, mean_marked_second_eq_histogram (Nat.succ_pos k) a b hab]
  simp only [Function.comp_apply, SecondMomentConstants.secondMoment_eq_scaled, mul_pow, hqeq]
  field_simp [hk, hq.ne']

private theorem probability_mono (E : FiniteExperiment) {P Q : E.Outcome → Prop}
    (h : ∀ z, P z → Q z) : E.probability P ≤ E.probability Q := by
  classical
  unfold FiniteExperiment.probability FiniteExperiment.on FiniteExperiment.mean
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (E.mass_nonneg z)
  by_cases hp : P z
  · simp [hp,h z hp]
  · simp [hp]; split <;> norm_num

open PoissonCells Pairing in
/-- The probability of a simple configuration with no marked rainbow
colouring vanishes. The cycle hypotheses are the ordinary unmarked ones. -/
theorem tendsto_simple_marked_failure_of_cell_limits {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {j : ℕ}
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i)
    (long : ∀ m : ℕ, ℕ → Pairing (6*m) → ℕ)
    (hMass : ∀ k c, Tendsto (fun m => (experimentMulSix m).probability (fun p => counts long k m p = c))
      atTop (𝓝 (cellMass 2 4 (fun i => cycleRate (i+3)) k c)))
    (hTilt : ∀ k c, Tendsto
      (fun m => (experimentMulSix m).on (fun p => counts long k m p = c) (normalizedRainbow m))
      atTop (𝓝 (cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c))) :
    Tendsto (fun k : ℕ => (experiment (Nat.succ_pos k) j).probability
      (fun z => z.1 ∈ simplePairings (6*(k+1)) ∧ markedCount a b z = 0)) atTop (𝓝 0) := by
  let E (k : ℕ) := experiment (Nat.succ_pos k) j
  let z k n (x : (E n).Outcome) := counts long k (n+1) x.1
  let Y n (x : (E n).Outcome) := normalizedMarked (Nat.succ_pos n) a b x
  let event n (x : (E n).Outcome) := x.1 ∈ simplePairings (6*(n+1))
  have hObs : ∀ k n x, allowed (z k n x) ↔ event n x :=
    fun _ _ x => x.1.mem_simplePairings_iff_no_short_cycles.symm
  have hM : ∀ k c, Tendsto (fun n => (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (cellMass 2 4 (fun i => cycleRate (i+3)) k c)) := by
    intro k c
    have he (n : ℕ) : (E n).probability (fun x => z k n x = c) =
        (experimentMulSix (n+1)).probability (fun p => counts long k (n+1) p = c) :=
      probability_pullback (Nat.succ_pos n) (fun p => counts long k (n+1) p = c)
    simpa only [he,Function.comp_def] using (hMass k c).comp (tendsto_add_atTop_nat 1)
  have hT : ∀ k c, Tendsto (fun n => (E n).on (fun x => z k n x = c) (Y n))
      atTop (𝓝 (cellTilt 2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3)) k c *
        cellMass 2 4 (fun i => cycleRate (i+3)) k c)) := by
    intro k c
    have he (n : ℕ) : (E n).on (fun x => z k n x = c) (Y n) =
        (experimentMulSix (n+1)).on (fun p => counts long k (n+1) p = c) (normalizedRainbow (n+1)) :=
      on_normalizedMarked_pullback (Nat.succ_pos n) a b hab (fun p => counts long k (n+1) p = c)
    simpa only [he,Function.comp_def] using (hTilt k c).comp (tendsto_add_atTop_nat 1)
  have hSecond : ∀ C > Real.exp cycleCorrectionSum,
      ∀ᶠ n in atTop, (E n).mean (fun x => Y n x ^ 2) < C := fun C hC =>
    (tendsto_order.1 (tendsto_marked_normalized_square_of_cover hcover a b hab)).2 C hC
  have h := PoissonCells.tendsto_failure_and_event E z Y event
    2 4 (23/75) (fun i => cycleRate (i+3)) (fun i => cycleShift (i+3))
    (by norm_num) (by norm_num) (fun _ => cycleRate_nonneg _)
    (r := 1/2) (by norm_num) (fun _ => cycleShift_lower (by omega)) summable_cycleCorrection_tail
    hObs hM hT (by rw [cycleCorrectionSum_split]; exact hSecond)
  refine squeeze_zero (fun k => FiniteExperiment.probability_nonneg _ _) (fun k => ?_) h.1
  apply probability_mono
  rintro x ⟨hx,hz⟩
  refine ⟨hx,?_⟩
  simp [Y, normalizedMarked, hz]

end OpenProblems.QEDE060.MarkedConfiguration
