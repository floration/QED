import Solutions.QEDE060.DiscreteLaplace
import Solutions.QEDE060.LatticeHistogram
import Solutions.QEDE060.SpectralTaylor

/-!
# Uniform expansion in the free spectral coordinates
-/

open Filter Finset
open scoped Topology
open QEDE060.DiscreteLaplace

namespace QEDE060.SpectralLattice

private def unitSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {y | sumSquares y = 1}

private theorem unitSphere_compact (ι : Type*) [Fintype ι] : IsCompact (unitSphere ι) := by
  refine (isCompact_Icc : IsCompact (Set.Icc (fun _ : ι => (-1 : ℝ)) (fun _ => 1))).of_isClosed_subset ?_ ?_
  · exact isClosed_eq continuous_sumSquares continuous_const
  · intro y hy
    have hnorm : sumSquares y = 1 := hy
    have habs (i : ι) : |y i| ≤ 1 := by
      apply abs_le_of_sq_le_sq _ zero_le_one
      rw [one_pow, ← hnorm]
      exact single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i)
    exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩

private theorem unitSphere_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] : (unitSphere ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∑ j, (if j = i then (1 : ℝ) else 0) ^ 2) = 1
  simp [ite_pow]

private theorem sumSquares_pos_of_ne {ι : Type*} [Fintype ι] {y : ι → ℝ} (hy : y ≠ 0) :
    0 < sumSquares y := by
  have hnot : ¬ ∀ i, y i = 0 := fun h => hy (funext h)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  exact (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i))

private theorem homogeneous_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {q : (ι → ℝ) → ℝ}
    (hcont : Continuous q) (hscale : ∀ (t : ℝ) (y : ι → ℝ), q (t • y) = t ^ 2 * q y) :
    ∃ c C : ℝ, (∀ y ≠ 0, 0 < q y) → 0 < c ∧
      0 < C ∧ ∀ y, c * sumSquares y ≤ q y ∧ q y ≤ C * sumSquares y := by
  obtain ⟨lo, hlo, hmin⟩ := (unitSphere_compact ι).exists_isMinOn (unitSphere_nonempty ι) hcont.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := (unitSphere_compact ι).exists_isMaxOn (unitSphere_nonempty ι) hcont.continuousOn
  refine ⟨q lo, max 1 (q hi), ?_⟩
  intro hpos
  have hlo' : lo ≠ 0 := by
    intro he
    have h : sumSquares lo = 1 := hlo
    simp [he, sumSquares] at h
  refine ⟨hpos lo hlo', lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y
  by_cases hy : y = 0
  · have hq : q (0 : ι → ℝ) = 0 := by simpa using hscale 0 (0 : ι → ℝ)
    simp [hy, hq, sumSquares]
  · let r := Real.sqrt (sumSquares y)
    let u : ι → ℝ := r⁻¹ • y
    have hr : 0 < r := Real.sqrt_pos.2 (sumSquares_pos_of_ne hy)
    have hr₂ : r ^ 2 = sumSquares y := Real.sq_sqrt (sumSquares_nonneg y)
    have hu : u ∈ unitSphere ι := by
      change sumSquares (r⁻¹ • y) = 1
      rw [sumSquares_smul, ← hr₂, inv_pow, inv_mul_cancel₀ (pow_pos hr _).ne']
    have hyu : r • u = y := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    have hq : q y = sumSquares y * q u := by rw [← hr₂, ← hscale, hyu]
    rw [hq, mul_comm (q lo), mul_comm (max 1 (q hi))]
    exact ⟨mul_le_mul_of_nonneg_left (hmin hu) (sumSquares_nonneg y),
      mul_le_mul_of_nonneg_left ((hmax hu).trans (le_max_right _ _)) (sumSquares_nonneg y)⟩

theorem quadratic_coercive {ι : Type*} [Fintype ι] [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * sumSquares x ≤ quadratic H x := by
  obtain ⟨c, _, h⟩ := homogeneous_bounds (continuous_quadratic H) (quadratic_smul H)
  have ⟨hc, _, h⟩ := h (fun x hx => hH.dotProduct_mulVec_pos hx)
  exact ⟨c, hc, fun x => (h x).1⟩

theorem spectralDirection_continuous : Continuous spectralDirection := spectralDirection.continuous_on_pi

private theorem continuous_edgeCoordinate (p : ColourPair) (i : Fin 4) :
    Continuous (fun d : SpectralArray => factorEdgeMass (d p) i) := by
  unfold factorEdgeMass
  apply continuous_finsetSum
  intro s _
  have h : Continuous (fun d : SpectralArray => d p s) :=
    (continuous_apply s).comp (continuous_apply p)
  exact h.mul continuous_const

private theorem continuous_spectralQuadraticSize : Continuous spectralQuadraticSize := by
  unfold spectralQuadraticSize
  apply Continuous.add
  · exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun s _ =>
      ((((continuous_apply s).comp (continuous_apply p)).pow 2).div_const _)
  · exact continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun i _ =>
      ((continuous_edgeCoordinate p i).pow 2).div_const _)

private theorem spectralQuadraticSize_scale (a : ℝ) (d : SpectralArray) :
    spectralQuadraticSize (a • d) = a ^ 2 * spectralQuadraticSize d := by
  have h (p : ColourPair) (i : Fin 4) : factorEdgeMass ((a • d) p) i = a * factorEdgeMass (d p) i :=
    factorEdgeMass_scale a (d p) i
  unfold spectralQuadraticSize
  simp_rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, div_eq_mul_inv,
    mul_assoc, ← mul_sum, mul_add]
  ring

private theorem spectralQuadraticSize_pos {d : SpectralArray} (hne : d ≠ 0) : 0 < spectralQuadraticSize d := by
  have hnot : ¬ ∀ p s, d p s = 0 := fun h => hne (funext fun p => funext (h p))
  obtain ⟨p, hp⟩ := not_forall.mp hnot
  obtain ⟨s, hs⟩ := not_forall.mp hp
  have hnonneg (p : ColourPair) (s : FactorSpectrum) : 0 ≤ d p s ^ 2 / uniformSpectralArray p s :=
    div_nonneg (sq_nonneg _) (uniformSpectralArray_pos p s).le
  have ht := (div_pos (sq_pos_of_ne_zero hs) (uniformSpectralArray_pos p s)).trans_le
    ((single_le_sum (fun t _ => hnonneg p t) (mem_univ s)).trans
      (single_le_sum (fun q _ => sum_nonneg fun t _ => hnonneg q t) (mem_univ p)))
  exact add_pos_of_pos_of_nonneg ht (by positivity)

private theorem spectralQuadraticSize_direction_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y, spectralQuadraticSize (spectralDirection y) ≤ C * sumSquares y := by
  have hcont : Continuous (spectralQuadraticSize ∘ spectralDirection) :=
    continuous_spectralQuadraticSize.comp spectralDirection_continuous
  have hscale (a : ℝ) (y : Fin 301 → ℝ) :
      (spectralQuadraticSize ∘ spectralDirection) (a • y) = a ^ 2 * (spectralQuadraticSize ∘ spectralDirection) y := by
    simp only [Function.comp_apply, map_smul, spectralQuadraticSize_scale]
  obtain ⟨_, C, h⟩ := homogeneous_bounds hcont hscale
  have ⟨_, hC, h⟩ := h (fun y hy => spectralQuadraticSize_pos (fun h =>
    hy (spectralDirection_injective (h.trans (map_zero spectralDirection).symm))))
  exact ⟨C, hC, fun y => (h y).2⟩

private noncomputable def relativeChange (z : SpectralArray) : ℝ :=
  (∑ p, ∑ s, |z p s| / uniformSpectralArray p s) +
    ∑ p, ∑ i, |factorEdgeMass (z p) i| / (5 / 36 : ℝ)

private theorem continuous_relativeChange : Continuous relativeChange := by
  unfold relativeChange
  apply Continuous.add
  · exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun s _ =>
      (((continuous_apply s).comp (continuous_apply p)).abs.div_const _)
  · exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun i _ =>
      (continuous_edgeCoordinate p i).abs.div_const _

theorem spectralDirection_relative_box {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin 301 → ℝ, (∀ i, |y i| ≤ r) →
      (∀ p s, |spectralDirection y p s| ≤ ε * uniformSpectralArray p s) ∧
      (∀ p i, |factorEdgeMass (spectralDirection y p) i| ≤ ε * (5 / 36 : ℝ)) := by
  have hzero : relativeChange (spectralDirection 0) = 0 := by
    simp [relativeChange, factorEdgeMass]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_relativeChange.comp spectralDirection_continuous).continuousAt.eventually_lt
      continuousAt_const (hzero ▸ hε))
  refine ⟨r / 2, by positivity, ?_⟩
  intro y hy
  let z := spectralDirection y
  have hdist : dist y 0 < r := by
    rw [dist_zero_right]
    have hn : ‖y‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => by simpa using hy i)
    linarith
  have hlt : relativeChange z < ε := hball hdist
  have hA (p : ColourPair) (s : FactorSpectrum) : 0 ≤ |z p s| / uniformSpectralArray p s :=
    div_nonneg (abs_nonneg _) (uniformSpectralArray_pos p s).le
  have hB (p : ColourPair) (i : Fin 4) : 0 ≤ |factorEdgeMass (z p) i| / (5 / 36 : ℝ) := by positivity
  constructor
  · intro p s
    apply (div_le_iff₀ (uniformSpectralArray_pos p s)).mp
    exact ((single_le_sum (fun t _ => hA p t) (mem_univ s)).trans
      ((single_le_sum (fun q _ => sum_nonneg fun t _ => hA q t) (mem_univ p)).trans
        (le_add_of_nonneg_right (sum_nonneg fun q _ => sum_nonneg fun i _ => hB q i)))).trans hlt.le
  · intro p i
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 36)).mp
    exact ((single_le_sum (fun j _ => hB p j) (mem_univ i)).trans
      ((single_le_sum (fun q _ => sum_nonneg fun j _ => hB q j) (mem_univ p)).trans
        (le_add_of_nonneg_left (sum_nonneg fun q _ => sum_nonneg fun s _ => hA q s)))).trans hlt.le

noncomputable def spectralChartObjective (y : Fin 301 → ℝ) : ℝ :=
  logSpectralObjective (uniformSpectralArray + spectralDirection y)

theorem spectralChartObjective_zero : spectralChartObjective 0 = uniformLogValue := by
  simp [spectralChartObjective, logSpectralObjective_uniform]

theorem spectralChart_quadraticExpansion {H : Matrix (Fin 301) (Fin 301) ℝ}
    (hH : ∀ y, quadratic H y = negativeSpectralHessian (spectralDirection y)) :
    QuadraticExpansion H spectralChartObjective := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := spectralQuadraticSize_direction_le
  let δ := min (1 / 2 : ℝ) (ε / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hC)
  obtain ⟨r, hr, hbox⟩ := spectralDirection_relative_box hδ
  refine ⟨r, hr, ?_⟩
  intro y hy
  obtain ⟨hcoord, hedge⟩ := hbox y hy
  rw [spectralChartObjective_zero, hH]
  have hTaylor := logSpectralObjective_uniform_quadratic (spectralDirection_isTangent y)
    hδ.le (min_le_left _ _) hcoord hedge
  have hεC : δ * C ≤ ε := (le_div_iff₀ hC).mp (min_le_right _ _)
  exact hTaylor.trans ((mul_le_mul_of_nonneg_left (hCbound y) hδ.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεC (sumSquares_nonneg y)))

end QEDE060.SpectralLattice
