import Solutions.QEDE060.HistogramWeight
import Solutions.QEDE060.LatticeHistogram

/-!
# The Stirling amplitude of a second-moment histogram

The 324 label factorials in the denominator and 19 factorials in the
numerator contribute the power `N^(-305/2)`.
-/

open Filter Finset
open scoped Nat Topology

namespace QEDE060.DoubleRainbow

open SpectralLattice

private theorem card_factorSpectrum : Fintype.card FactorSpectrum = 36 := by decide

private theorem card_jointLabel : Fintype.card JointLabel = 324 := by
  rw [Fintype.card_prod, card_factorSpectrum, Fintype.card_prod, Fintype.card_fin]

variable {m : ℕ}

/-- The 18 edge counts, keeping one direction of each allowed pair. -/
def histogramActualEdgeMass (h : JointHistogram m) (e : Fin 18) : ℕ :=
  histogramEdgeMass h (edgeColourPair e).1 (edgeColourPair e).2

noncomputable def histogramEdgeRatio (h : JointHistogram m) (e : Fin 18) : ℝ :=
  (histogramActualEdgeMass h e : ℝ) / (6 * m : ℕ)

noncomputable def histogramLabelRatio (h : JointHistogram m) (l : JointLabel) : ℝ :=
  (histogramCount h l : ℝ) / (6 * m : ℕ)

theorem histogramLabelRatio_eq (h : JointHistogram m) (l : JointLabel) :
    histogramLabelRatio h l = normalizedSpectralHistogram h l.1 l.2 := rfl

theorem histogramEdgeRatio_eq (h : JointHistogram m) (e : Fin 18) :
    histogramEdgeRatio h e =
      spectralEdgeMass (normalizedSpectralHistogram h) (edgeColourPair e).1 (edgeColourPair e).2 := by
  rw [histogramEdgeRatio, histogramActualEdgeMass, normalizedSpectralHistogram_edgeMass]

noncomputable def histogramLogAmplitude (h : JointHistogram m) : ℝ :=
  -(305 / 2 : ℝ) * Real.log 2 + Real.log (Stirling.stirlingSeq (6 * m)) +
    (∑ e : Fin 18, Real.log (Stirling.stirlingSeq (histogramActualEdgeMass h e))) -
    (∑ l : JointLabel, Real.log (Stirling.stirlingSeq (histogramCount h l))) +
    ((∑ e : Fin 18, Real.log (histogramEdgeRatio h e)) -
      (∑ l : JointLabel, Real.log (histogramLabelRatio h l))) / 2

noncomputable def histogramAmplitude (h : JointHistogram m) : ℝ :=
  Real.exp (histogramLogAmplitude h)

theorem histogramAmplitude_pos (h : JointHistogram m) : 0 < histogramAmplitude h :=
  Real.exp_pos _

private def positiveSpectrum : FactorSpectrum :=
  ⟨(2, 1, 1, 1), by decide⟩

private theorem positiveSpectrum_count : ∀ i, 0 < spectrumCount positiveSpectrum i := by decide

theorem histogramActualEdgeMass_pos_of_counts {h : JointHistogram m}
    (hd : ∀ l, 0 < histogramCount h l) (e : Fin 18) :
    0 < histogramActualEdgeMass h e := by
  rw [histogramActualEdgeMass, histogramEdgeMass_coords (edgeColourPair_adjacent e)]
  let p := (edgeColourPair e).1
  let i := tangentSlot p (edgeColourPair e).2
  let f (s : FactorSpectrum) := histogramCount h (p, s) * spectrumCount s i
  have hpos : 0 < f positiveSpectrum :=
    Nat.mul_pos (hd (p, positiveSpectrum)) (positiveSpectrum_count i)
  change 0 < ∑ s, f s
  exact hpos.trans_le (single_le_sum (f := f) (fun s _ => Nat.zero_le (f s)) (mem_univ positiveSpectrum))

theorem histogramActualEdgeMass_le (h : JointHistogram m) (e : Fin 18) :
    histogramActualEdgeMass h e ≤ 5 * (6 * m) := by
  have hle := histogramMatchingMass_le h (edgeColourPair e)
  simpa only [histogramMatchingMass, edgeColourPair_ordered, if_true, histogramActualEdgeMass] using hle

private theorem log_factorial_eq_main_stirling {z : ℕ} (hz : 0 < z) :
    Real.log (z ! : ℝ) = logFactorialMain z + Real.log (Stirling.stirlingSeq z) +
      (1 / 2 : ℝ) * Real.log (2 * (z : ℝ)) := by
  have h := Stirling.log_stirlingSeq_formula z
  rw [Real.log_div (Nat.cast_ne_zero.mpr hz.ne') (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold logFactorialMain
  linarith only [h]

private theorem log_twice_count_eq {z N : ℕ} (hz : 0 < z) (hN : 0 < N) :
    Real.log (2 * (z : ℝ)) = Real.log 2 + Real.log (N : ℝ) +
      Real.log ((z : ℝ) / (N : ℝ)) := by
  have hz' : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  rw [Real.log_mul (by norm_num) hz', Real.log_div hz' (Nat.cast_ne_zero.mpr hN.ne')]
  ring

theorem log_histogram_weight_eq_log_main_amplitude (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h)
    (hd : ∀ l, 0 < histogramCount h l) :
    Real.log (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) =
      histogramLogMain h + histogramLogAmplitude h - (305 / 2 : ℝ) * Real.log (6 * m : ℕ) := by
  have hN : 0 < 6 * m := Nat.mul_pos (by decide) hm
  have hLog := sum_matchingMass_eq_edges h (f := fun z => Real.log (z ! : ℝ)) (by simp)
  have hMain := sum_matchingMass_eq_edges h (f := logFactorialMain) (by simp [logFactorialMain])
  change _ = ∑ e : Fin 18, Real.log ((histogramActualEdgeMass h e)! : ℝ) at hLog
  change _ = ∑ e : Fin 18, logFactorialMain (histogramActualEdgeMass h e) at hMain
  have hLabel (l : JointLabel) :
      Real.log ((histogramCount h l)! : ℝ) = logFactorialMain (histogramCount h l) +
        Real.log (Stirling.stirlingSeq (histogramCount h l)) +
        (1 / 2 : ℝ) * (Real.log 2 + Real.log (6 * m : ℕ) + Real.log (histogramLabelRatio h l)) := by
    rw [log_factorial_eq_main_stirling (hd l), log_twice_count_eq (hd l) hN]
    rfl
  have hEdge (e : Fin 18) :
      Real.log ((histogramActualEdgeMass h e)! : ℝ) = logFactorialMain (histogramActualEdgeMass h e) +
        Real.log (Stirling.stirlingSeq (histogramActualEdgeMass h e)) +
        (1 / 2 : ℝ) * (Real.log 2 + Real.log (6 * m : ℕ) + Real.log (histogramEdgeRatio h e)) := by
    have he := histogramActualEdgeMass_pos_of_counts hd e
    rw [log_factorial_eq_main_stirling he, log_twice_count_eq he hN]
    rfl
  rw [log_histogram_weight_decompose hb hr, hLog, histogramLogMain, hMain, histogramLogAmplitude]
  change Real.log ((6 * m : ℕ)! : ℝ) - (∑ l : JointLabel, Real.log ((histogramCount h l)! : ℝ)) +
      (∑ l : JointLabel, (histogramCount h l : ℝ) * Real.log (spectrumWeight l.2 : ℝ)) +
      (∑ e : Fin 18, Real.log ((histogramActualEdgeMass h e)! : ℝ)) = _
  rw [log_factorial_eq_main_stirling hN, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hN.ne')]
  simp_rw [hLabel, hEdge, mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    card_jointLabel, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The exact prefactor after extracting the exponential main term. -/
theorem histogram_weight_eq_main_amplitude (hm : 0 < m) {h : JointHistogram m}
    (hb : histogramHasBalancedMargins h) (hr : histogramReciprocal h)
    (hd : ∀ l, 0 < histogramCount h l) :
    (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) =
      Real.exp (histogramLogMain h) * histogramAmplitude h / (Real.sqrt (6 * m : ℕ)) ^ 305 := by
  have hW : (0 : ℝ) < (↑(Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (histogramWeight_pos hb hr)
  have hN : (0 : ℝ) < (6 * m : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hm)
  have hpow : Real.log ((Real.sqrt (6 * m : ℕ)) ^ 305) =
      (305 / 2 : ℝ) * Real.log (6 * m : ℕ) := by
    rw [Real.log_pow, Real.log_sqrt hN.le]
    norm_num
    ring
  rw [← Real.exp_log hW, log_histogram_weight_eq_log_main_amplitude hm hb hr hd, Real.exp_sub,
    Real.exp_add, ← hpow, Real.exp_log (pow_pos (Real.sqrt_pos.2 hN) _)]
  rfl

private theorem log_stirling_le_one {z : ℕ} (hz : 0 < z) :
    Real.log (Stirling.stirlingSeq z) ≤ Real.log (Stirling.stirlingSeq 1) := by
  cases z with
  | zero => omega
  | succ z => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le z)

private theorem log_sqrt_pi_le_log_stirling {z : ℕ} (hz : 0 < z) :
    Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq z) :=
  Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hz.ne')

/-- A bound depending only on the lower bound for normalized label counts. -/
noncomputable def histogramAmplitudeBound (δ : ℝ) : ℝ :=
  Real.exp (-(305 / 2 : ℝ) * Real.log 2 + 19 * Real.log (Stirling.stirlingSeq 1) -
    324 * Real.log (Real.sqrt Real.pi) + (18 * Real.log 5 - 324 * Real.log δ) / 2)

theorem histogramAmplitudeBound_pos (δ : ℝ) : 0 < histogramAmplitudeBound δ := Real.exp_pos _

theorem histogramAmplitude_le {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m) {h : JointHistogram m}
    (hbox : ∀ l, δ ≤ histogramLabelRatio h l) : histogramAmplitude h ≤ histogramAmplitudeBound δ := by
  have hN : 0 < 6 * m := Nat.mul_pos (by decide) hm
  have hd (l : JointLabel) : 0 < histogramCount h l := by
    by_contra! hno
    have hz : histogramCount h l = 0 := Nat.eq_zero_of_le_zero hno
    have hh := hbox l
    simp only [histogramLabelRatio, hz, Nat.cast_zero, zero_div] at hh
    exact hδ.not_ge hh
  have hM (e : Fin 18) : 0 < histogramActualEdgeMass h e :=
    histogramActualEdgeMass_pos_of_counts hd e
  have hN' : (0 : ℝ) < (6 * m : ℕ) := Nat.cast_pos.mpr hN
  have hM' (e : Fin 18) : 0 < histogramEdgeRatio h e := div_pos (Nat.cast_pos.mpr (hM e)) hN'
  have hUpper (e : Fin 18) : histogramEdgeRatio h e ≤ 5 := by
    apply (div_le_iff₀ hN').2
    exact_mod_cast histogramActualEdgeMass_le h e
  have hS₀ := log_stirling_le_one hN
  have hS₁ : (∑ e : Fin 18, Real.log (Stirling.stirlingSeq (histogramActualEdgeMass h e))) ≤
      18 * Real.log (Stirling.stirlingSeq 1) := by
    calc
      _ ≤ ∑ _e : Fin 18, Real.log (Stirling.stirlingSeq 1) :=
        sum_le_sum fun e _ => log_stirling_le_one (hM e)
      _ = _ := by norm_num [sum_const, nsmul_eq_mul]
  have hS₂ : 324 * Real.log (Real.sqrt Real.pi) ≤
      ∑ l : JointLabel, Real.log (Stirling.stirlingSeq (histogramCount h l)) := by
    calc
      _ = ∑ _l : JointLabel, Real.log (Real.sqrt Real.pi) := by
        simp only [sum_const, card_univ, card_jointLabel, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ _ := sum_le_sum fun l _ => log_sqrt_pi_le_log_stirling (hd l)
  have hEdges : (∑ e : Fin 18, Real.log (histogramEdgeRatio h e)) ≤ 18 * Real.log 5 := by
    calc
      _ ≤ ∑ _e : Fin 18, Real.log (5 : ℝ) :=
        sum_le_sum fun e _ => Real.log_le_log (hM' e) (hUpper e)
      _ = _ := by norm_num [sum_const, nsmul_eq_mul]
  have hLabels : 324 * Real.log δ ≤ ∑ l : JointLabel, Real.log (histogramLabelRatio h l) := by
    calc
      _ = ∑ _l : JointLabel, Real.log δ := by
        simp only [sum_const, card_univ, card_jointLabel, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ _ := sum_le_sum fun l _ => Real.log_le_log hδ (hbox l)
  unfold histogramAmplitude histogramAmplitudeBound
  apply Real.exp_le_exp.mpr
  unfold histogramLogAmplitude
  linarith only [hS₀, hS₁, hS₂, hEdges, hLabels]

private theorem uniformLabelRatio_pos (l : JointLabel) : 0 < uniformSpectralArray l.1 l.2 :=
  mul_pos (by norm_num) (div_pos (factorSpectrumWeight_pos l.2) (by norm_num))

private theorem tendsto_count_of_tendsto_ratio {M N : ℕ → ℕ} {u : ℝ}
    (hN : Tendsto N atTop atTop) (hu : 0 < u)
    (hRatio : Tendsto (fun n => (M n : ℝ) / N n) atTop (𝓝 u)) :
    Tendsto M atTop atTop := by
  have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  apply tendsto_atTop.2
  intro b
  have hhalf : 0 < u / 2 := by linarith
  filter_upwards [hN'.eventually_ge_atTop (max 1 ((b : ℝ) / (u / 2))),
    hRatio.eventually_const_lt (half_lt_self hu)] with n hn hm
  have hpos : (0 : ℝ) < N n := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have hb : (b : ℝ) ≤ (u / 2) * (N n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hhalf).mp ((le_max_right _ _).trans hn)
  exact_mod_cast hb.trans ((lt_div_iff₀ hpos).mp hm).le

private theorem tendsto_log_stirling {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => Real.log (Stirling.stirlingSeq (M n))) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
  (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hM)

theorem tendsto_histogramEdgeRatio {m : ℕ → ℕ} {h : ∀ n, JointHistogram (m n)}
    (hSpectra : Tendsto (fun n => normalizedSpectralHistogram (h n)) atTop (𝓝 uniformSpectralArray))
    (e : Fin 18) : Tendsto (fun n => histogramEdgeRatio (h n) e) atTop (𝓝 (5 / 36 : ℝ)) := by
  let p := (edgeColourPair e).1
  let q := (edgeColourPair e).2
  let i := tangentSlot p q
  have hmass (n : ℕ) : histogramEdgeRatio (h n) e =
      factorEdgeMass (normalizedSpectralHistogram (h n) p) i := by
    rw [histogramEdgeRatio_eq]
    simp only [spectralEdgeMass, edgeColourPair_adjacent e, if_true, p, q, i]
  have hUnif : factorEdgeMass (uniformSpectralArray p) i = (5 / 36 : ℝ) := by
    change factorEdgeMass (fun s => (1 / 9 : ℝ) * uniformSpectrumProbability s) i = _
    rw [factorEdgeMass_scale, uniformSpectrumProbability_mean]
    norm_num
  rw [← hUnif]
  simp_rw [hmass, factorEdgeMass]
  exact tendsto_finsetSum univ fun s _ =>
    ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hSpectra p)) s).mul tendsto_const_nhds

private noncomputable def uniformLogDensity : ℝ :=
  ((∑ _e : Fin 18, Real.log (5 / 36 : ℝ)) -
    (∑ l : JointLabel, Real.log (uniformSpectralArray l.1 l.2))) / 2

/-- The product of normalized square-root factors at the uniform array. -/
noncomputable def uniformHistogramDensityFactor : ℝ := Real.exp uniformLogDensity

private theorem tendsto_histogramLogAmplitude {m : ℕ → ℕ} {h : ∀ n, JointHistogram (m n)}
    (hN : Tendsto (fun n => 6 * m n) atTop atTop)
    (hSpectra : Tendsto (fun n => normalizedSpectralHistogram (h n)) atTop (𝓝 uniformSpectralArray)) :
    Tendsto (fun n => histogramLogAmplitude (h n)) atTop
      (𝓝 (uniformLogDensity - Real.log ((Real.sqrt (2 * Real.pi)) ^ 305))) := by
  let L := Real.log (Real.sqrt Real.pi)
  have hD (l : JointLabel) : Tendsto (fun n => histogramLabelRatio (h n) l) atTop
      (𝓝 (uniformSpectralArray l.1 l.2)) := by
    rw [show (fun n => histogramLabelRatio (h n) l) =
      (fun n => normalizedSpectralHistogram (h n) l.1 l.2) from funext fun n => histogramLabelRatio_eq _ _]
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hSpectra l.1)) l.2
  have hE := tendsto_histogramEdgeRatio hSpectra
  have hSE : Tendsto (fun n => ∑ e : Fin 18, Real.log (Stirling.stirlingSeq (histogramActualEdgeMass (h n) e)))
      atTop (𝓝 (18 * L)) := by
    have h₁ (e : Fin 18) := tendsto_log_stirling
      (tendsto_count_of_tendsto_ratio hN (by norm_num : (0 : ℝ) < 5 / 36) (hE e))
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      tendsto_finsetSum (univ : Finset (Fin 18)) (fun e _ => h₁ e)
  have hSD : Tendsto (fun n => ∑ l : JointLabel, Real.log (Stirling.stirlingSeq (histogramCount (h n) l)))
      atTop (𝓝 (324 * L)) := by
    have h₁ (l : JointLabel) := tendsto_log_stirling
      (tendsto_count_of_tendsto_ratio hN (uniformLabelRatio_pos l) (hD l))
    simpa only [sum_const, card_univ, card_jointLabel, nsmul_eq_mul, Nat.cast_ofNat] using
      tendsto_finsetSum (univ : Finset JointLabel) (fun l _ => h₁ l)
  have hLogE : Tendsto (fun n => ∑ e : Fin 18, Real.log (histogramEdgeRatio (h n) e))
      atTop (𝓝 (∑ _e : Fin 18, Real.log (5 / 36 : ℝ))) :=
    tendsto_finsetSum _ fun e _ =>
      (Real.continuousAt_log (by norm_num : (5 / 36 : ℝ) ≠ 0)).tendsto.comp (hE e)
  have hLogD : Tendsto (fun n => ∑ l : JointLabel, Real.log (histogramLabelRatio (h n) l))
      atTop (𝓝 (∑ l : JointLabel, Real.log (uniformSpectralArray l.1 l.2))) :=
    tendsto_finsetSum _ fun l _ =>
      (Real.continuousAt_log (uniformLabelRatio_pos l).ne').tendsto.comp (hD l)
  have hh := (((tendsto_const_nhds (x := -(305 / 2 : ℝ) * Real.log 2)).add
      (tendsto_log_stirling hN)).add hSE).sub hSD
  have hAll := hh.add ((hLogE.sub hLogD).div_const 2)
  have hπ : Real.log ((Real.sqrt (2 * Real.pi)) ^ 305) =
      (305 / 2 : ℝ) * Real.log 2 + 305 * L := by
    rw [Real.log_pow, Real.log_sqrt (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']
    unfold L
    rw [Real.log_sqrt Real.pi_pos.le]
    norm_num
    ring
  have heq : -(305 / 2 : ℝ) * Real.log 2 + L + 18 * L - 324 * L +
      ((∑ _e : Fin 18, Real.log (5 / 36 : ℝ)) -
        (∑ l : JointLabel, Real.log (uniformSpectralArray l.1 l.2))) / 2 =
      uniformLogDensity - Real.log ((Real.sqrt (2 * Real.pi)) ^ 305) := by
    rw [hπ]
    unfold uniformLogDensity
    ring
  rw [← heq]
  exact hAll

theorem tendsto_histogramAmplitude {m : ℕ → ℕ} {h : ∀ n, JointHistogram (m n)}
    (hN : Tendsto (fun n => 6 * m n) atTop atTop)
    (hSpectra : Tendsto (fun n => normalizedSpectralHistogram (h n)) atTop (𝓝 uniformSpectralArray)) :
    Tendsto (fun n => histogramAmplitude (h n)) atTop
      (𝓝 (uniformHistogramDensityFactor / (Real.sqrt (2 * Real.pi)) ^ 305)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_histogramLogAmplitude hN hSpectra)
  simpa only [Function.comp_def, histogramAmplitude, uniformHistogramDensityFactor, Real.exp_sub,
    Real.exp_log (by positivity : 0 < (Real.sqrt (2 * Real.pi)) ^ 305)] using ht

private def weightTwoExp (s : FactorSpectrum) : ℕ :=
  if spectrumWeight s = 5 then 0 else
    if spectrumWeight s = 10 ∨ spectrumWeight s = 30 then 1 else 2

private def weightThreeExp (s : FactorSpectrum) : ℕ :=
  if spectrumWeight s = 30 ∨ spectrumWeight s = 60 then 1 else 0

private theorem spectrumWeight_factored : ∀ s,
    spectrumWeight s = 2 ^ weightTwoExp s * 3 ^ weightThreeExp s * 5 := by decide

private theorem sum_weightTwoExp : ∑ s : FactorSpectrum, weightTwoExp s = 48 := by decide
private theorem sum_weightThreeExp : ∑ s : FactorSpectrum, weightThreeExp s = 16 := by decide

private theorem sum_log_spectrumWeight :
    (∑ s : FactorSpectrum, Real.log (spectrumWeight s : ℝ)) =
      48 * Real.log 2 + 16 * Real.log 3 + 36 * Real.log 5 := by
  have h (s : FactorSpectrum) : Real.log (spectrumWeight s : ℝ) =
      (weightTwoExp s : ℝ) * Real.log 2 + (weightThreeExp s : ℝ) * Real.log 3 + Real.log 5 := by
    have he : (spectrumWeight s : ℝ) = (2 : ℝ) ^ weightTwoExp s * 3 ^ weightThreeExp s * 5 := by
      exact_mod_cast spectrumWeight_factored s
    rw [he, Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
  simp_rw [h, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, sum_weightTwoExp, sum_weightThreeExp,
    sum_const, card_univ, card_factorSpectrum, nsmul_eq_mul, Nat.cast_ofNat]

private theorem uniformReference_log_eq (l : JointLabel) :
    Real.log (uniformSpectralArray l.1 l.2) = Real.log (spectrumWeight l.2 : ℝ) - Real.log 8100 := by
  have h : uniformSpectralArray l.1 l.2 = (spectrumWeight l.2 : ℝ) / 8100 := by
    change (1 / 9 : ℝ) * ((spectrumWeight l.2 : ℝ) / 900) = _
    ring
  rw [h, Real.log_div (show (spectrumWeight l.2 : ℝ) ≠ 0 from (factorSpectrumWeight_pos l.2).ne')
    (by norm_num)]

private theorem uniformLogDensity_eq :
    uniformLogDensity = 90 * Real.log 2 + 558 * Real.log 3 + 171 * Real.log 5 := by
  have he : Real.log (5 / 36 : ℝ) = Real.log 5 - (2 * Real.log 2 + 2 * Real.log 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
  have h₈₁₀₀ : Real.log (8100 : ℝ) = 2 * Real.log 2 + 4 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (8100 : ℝ) = 2 ^ 2 * 3 ^ 4 * 5 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
  have hLabels : (∑ l : JointLabel, Real.log (spectrumWeight l.2 : ℝ)) =
      9 * (48 * Real.log 2 + 16 * Real.log 3 + 36 * Real.log 5) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_log_spectrumWeight, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  unfold uniformLogDensity
  simp only [uniformReference_log_eq, he, sum_sub_distrib, hLabels, sum_const, card_univ,
    card_jointLabel, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h₈₁₀₀]
  ring

theorem uniformHistogramDensityFactor_eq :
    uniformHistogramDensityFactor = (2 : ℝ) ^ 90 * 3 ^ 558 * 5 ^ 171 := by
  have h₂ : Real.exp (90 * Real.log 2) = (2 : ℝ) ^ 90 := by
    simpa only [Nat.cast_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_nat_mul (Real.log 2) 90
  have h₃ : Real.exp (558 * Real.log 3) = (3 : ℝ) ^ 558 := by
    simpa only [Nat.cast_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 3)] using
      Real.exp_nat_mul (Real.log 3) 558
  have h₅ : Real.exp (171 * Real.log 5) = (5 : ℝ) ^ 171 := by
    simpa only [Nat.cast_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 5)] using
      Real.exp_nat_mul (Real.log 5) 171
  rw [uniformHistogramDensityFactor, uniformLogDensity_eq, Real.exp_add, Real.exp_add]
  rw [h₂, h₃, h₅]

theorem tendsto_histogramAmplitude_at_uniform {m : ℕ → ℕ} {h : ∀ n, JointHistogram (m n)}
    (hN : Tendsto (fun n => 6 * m n) atTop atTop)
    (hSpectra : Tendsto (fun n => normalizedSpectralHistogram (h n)) atTop (𝓝 uniformSpectralArray)) :
    Tendsto (fun n => histogramAmplitude (h n)) atTop
      (𝓝 (((2 : ℝ) ^ 90 * 3 ^ 558 * 5 ^ 171) / (Real.sqrt (2 * Real.pi)) ^ 305)) := by
  rw [← uniformHistogramDensityFactor_eq]
  exact tendsto_histogramAmplitude hN hSpectra

end QEDE060.DoubleRainbow
