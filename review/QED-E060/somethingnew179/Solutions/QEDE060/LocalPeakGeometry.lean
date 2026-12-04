import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Solutions.QEDE060.UniformHessian

/-! The feasible edge lift and the sphere comparison near the uniform point. -/

open scoped BigOperators
open Set

namespace QEDE060.LocalPeakGeometry

open UniformHessian

abbrev EdgeVector := Fin 18 → ℝ
abbrev OverlapVector := Fin 9 → ℝ

/-- The two margins of an overlap change both vanish. -/
def ZeroMargins (h : OverlapVector) : Prop :=
  ∀ a, (∑ v, if marginMember a v then h v else 0) = 0

private def firstMargin (v : Fin 9) : Fin 6 := ⟨v.val / 3, by omega⟩
private def secondMargin (v : Fin 9) : Fin 6 := ⟨3 + v.val % 3, by omega⟩
private def countMargin (a : Fin 6) (v : Fin 9) : ℤ := if marginMember a v then 1 else 0

private theorem cast_indicator (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : ℤ) : ℝ) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

theorem zeroMargins_sum (h : OverlapVector) (hm : ZeroMargins h) : ∑ v, h v = 0 := by
  have hcover : ∀ v, ∑ a : Fin 3, countMargin ⟨a.val, by omega⟩ v = 1 := by decide +kernel
  have hh (v : Fin 9) : ∑ a : Fin 3, (countMargin ⟨a.val, by omega⟩ v : ℝ) = 1 := by
    exact_mod_cast hcover v
  have hz (a : Fin 3) : ∑ v, (countMargin ⟨a.val, by omega⟩ v : ℝ) * h v = 0 := by
    simpa only [countMargin, cast_indicator, ite_mul, one_mul, zero_mul]
      using hm ⟨a.val, by omega⟩
  calc
    ∑ v, h v = ∑ v, ∑ a : Fin 3, (countMargin ⟨a.val, by omega⟩ v : ℝ) * h v := by
      simp only [← Finset.sum_mul, hh, one_mul]
    _ = 0 := by rw [Finset.sum_comm]; simp [hz]

private def neighbor (v : Fin 9) (j : Fin 4) : Fin 9 :=
  if (edge (incident v j)).1 = v then (edge (incident v j)).2 else (edge (incident v j)).1

private def neighborEntry (v w : Fin 9) : ℤ := ∑ j, if neighbor v j = w then 1 else 0

private theorem neighborEntry_eq : ∀ v w,
    neighborEntry v w = 1 - countMargin (firstMargin v) w - countMargin (secondMargin v) w +
      (if v = w then 1 else 0) := by
  decide +kernel

private theorem neighbor_action (h : OverlapVector) (hm : ZeroMargins h) (v : Fin 9) :
    ∑ w, (neighborEntry v w : ℝ) * h w = h v := by
  have hrow (a : Fin 6) : ∑ w, (countMargin a w : ℝ) * h w = 0 := by
    simpa only [countMargin, cast_indicator, ite_mul, one_mul, zero_mul] using hm a
  simp only [neighborEntry_eq, Int.cast_add, Int.cast_sub, Int.cast_one, cast_indicator,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    zeroMargins_sum h hm, hrow, sub_zero, zero_add]

private theorem neighbor_sum (h : OverlapVector) (hm : ZeroMargins h) (v : Fin 9) :
    ∑ j, h (neighbor v j) = h v := by
  rw [← neighbor_action h hm v]
  simp only [neighborEntry, Int.cast_sum, Finset.sum_mul, cast_indicator, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Add one overlap change at each endpoint of an edge. -/
def edgeLift (h : OverlapVector) : EdgeVector := fun e => h (edge e).1 + h (edge e).2

private theorem edgeLift_incident (h : OverlapVector) (v : Fin 9) (j : Fin 4) :
    edgeLift h (incident v j) = h v + h (neighbor v j) := by
  have hh : ∀ v j, (edge (incident v j)).1 = v ∨ (edge (incident v j)).2 = v := by decide +kernel
  rcases hh v j with h₁ | h₂
  · simp [edgeLift, neighbor, h₁]
  · simp [edgeLift, neighbor, h₂]
    split <;> simp_all [add_comm]

/-- The lift has exactly the prescribed degree changes. -/
theorem edgeLift_degree (h : OverlapVector) (hm : ZeroMargins h) (v : Fin 9) :
    degreeChange (edgeLift h) v = h v := by
  simp only [degreeChange, edgeLift_incident, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, neighbor_sum h hm]
  ring

private def liftCoeff (e : Fin 18) (v : Fin 9) : ℤ :=
  (if (edge e).1 = v then 1 else 0) + (if (edge e).2 = v then 1 else 0)

private theorem liftCoeff_gram : ∀ v w,
    ∑ e, liftCoeff e v * liftCoeff e w = (if v = w then 4 else 0) + neighborEntry v w := by
  decide +kernel

private theorem edgeLift_linear (h : OverlapVector) (e : Fin 18) :
    edgeLift h e = ∑ v, (liftCoeff e v : ℝ) * h v := by
  simp only [edgeLift, liftCoeff, Int.cast_add, cast_indicator,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The lift multiplies the squared Euclidean norm by five on the margin tangent. -/
theorem edgeLift_normSq (h : OverlapVector) (hm : ZeroMargins h) :
    (∑ e, edgeLift h e ^ 2) = 5 * ∑ v, h v ^ 2 := by
  have hgram (v w : Fin 9) : ∑ e, (liftCoeff e v : ℝ) * (liftCoeff e w : ℝ) =
      (if v = w then (4 : ℝ) else 0) + (neighborEntry v w : ℝ) := by
    exact_mod_cast liftCoeff_gram v w
  have hw := weighted_square_expansion (fun _ : Fin 18 => (1 : ℝ))
    (fun e v => (liftCoeff e v : ℝ)) h
  simp only [one_mul, ← edgeLift_linear] at hw
  rw [hw]
  simp_rw [hgram]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hh : (∑ w, (neighborEntry v w : ℝ) * h v * h w) = h v ^ 2 := by
    calc
      _ = h v * ∑ w, (neighborEntry v w : ℝ) * h w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = _ := by rw [neighbor_action h hm, pow_two]
  simp only [add_mul, Finset.sum_add_distrib, hh, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- Uniform edge weights. -/
noncomputable def uniformEdges : EdgeVector := fun _ => 5 / 36

/-- The feasible lift of a nearby overlap perturbation. -/
noncomputable def liftedEdges (h : OverlapVector) : EdgeVector := uniformEdges + edgeLift h

/-- Squared Euclidean distance between edge vectors. -/
noncomputable def distanceSq (a b : EdgeVector) : ℝ := ∑ e, (a e - b e) ^ 2

/-- Every lifted edge weight is positive in the chosen overlap neighborhood. -/
theorem liftedEdges_pos (h : OverlapVector) (hclose : ∀ v, |h v| ≤ (1 / 10000000 : ℝ)) :
    ∀ e, 0 < liftedEdges h e := by
  intro e
  have h₁ := (abs_le.mp (hclose (edge e).1)).1
  have h₂ := (abs_le.mp (hclose (edge e).2)).1
  change (0 : ℝ) < 5 / 36 + (h (edge e).1 + h (edge e).2)
  linarith

/-- The lifted edge weights have the prescribed overlap. -/
theorem liftedEdges_degree (h : OverlapVector) (hm : ZeroMargins h) (v : Fin 9) :
    degreeChange (liftedEdges h) v = 1 / 9 + h v := by
  have hc : degreeChange uniformEdges v = 1 / 9 := by
    norm_num [degreeChange, uniformEdges, Finset.sum_const, nsmul_eq_mul]
  rw [← edgeLift_degree h hm v, ← hc]
  simp only [degreeChange, liftedEdges, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- The explicit lift remains inside the edge ball of radius `10⁻⁵`. -/
theorem liftedEdges_distance (h : OverlapVector) (hm : ZeroMargins h)
    (hclose : ∀ v, |h v| ≤ (1 / 10000000 : ℝ)) :
    distanceSq (liftedEdges h) uniformEdges ≤ 45 / 100000000000000 := by
  simp only [distanceSq, liftedEdges, Pi.add_apply, add_sub_cancel_left, edgeLift_normSq h hm]
  calc
    _ ≤ 5 * ∑ _v : Fin 9, (1 / 10000000 : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro v _
      have hc := abs_le.mp (hclose v)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (by linarith [hc.1] :
        0 ≤ (1 / 10000000 : ℝ) + h v)]
    _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]

/-- The guaranteed lift loss is smaller than the guaranteed sphere loss. -/
theorem liftLoss_lt_sphereLoss :
    (7 : ℝ) * (45 / 100000000000000) < (1 / 8) * (1 / 10000000000) := by norm_num

private noncomputable def segmentPoint (a b : EdgeVector) (t : ℝ) : EdgeVector :=
  (1 - t) • a + t • b

private theorem segmentRadius_continuous (a b center : EdgeVector) :
    Continuous (fun t => distanceSq (segmentPoint a b t) center) := by
  simp only [distanceSq, segmentPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply continuous_finsetSum
  intro e _
  exact ((((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).sub continuous_const).pow 2

/-- A segment crosses any squared radius between its endpoint radii. -/
theorem exists_segmentPoint_on_sphere {center a b : EdgeVector} {radiusSq : ℝ}
    (hinside : distanceSq a center ≤ radiusSq) (houtside : radiusSq ≤ distanceSq b center) :
    ∃ t ∈ Icc (0 : ℝ) 1, distanceSq ((1 - t) • a + t • b) center = radiusSq := by
  have hinterval : radiusSq ∈ Icc (distanceSq (segmentPoint a b 0) center)
      (distanceSq (segmentPoint a b 1) center) := by
    simpa [segmentPoint] using (show radiusSq ∈ Icc (distanceSq a center) (distanceSq b center) from
      ⟨hinside, houtside⟩)
  exact intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (segmentRadius_continuous a b center).continuousOn hinterval

set_option maxHeartbeats 600000 in
/-- If all points of a sphere in a fixed concavity domain lie below an interior
point, then exterior points in the same domain also lie below it. -/
theorem sphere_exclusion {D : Set EdgeVector} {f : EdgeVector → ℝ}
    (hf : ConcaveOn ℝ D f) {center a b : EdgeVector} (ha : a ∈ D) (hb : b ∈ D)
    {radiusSq : ℝ} (hinside : distanceSq a center < radiusSq)
    (houtside : radiusSq < distanceSq b center)
    (hsphere : ∀ p ∈ D, distanceSq p center = radiusSq → f p < f a) : f b < f a := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ := exists_segmentPoint_on_sphere hinside.le houtside.le
  have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hone : (1 - t) + t = 1 := by ring
  have hp : segmentPoint a b t ∈ D := hf.1 ha hb hnonneg ht₀ hone
  have hlow := hf.2 ha hb hnonneg ht₀ hone
  change (1 - t) * f a + t * f b ≤ f (segmentPoint a b t) at hlow
  have hhigh := hsphere _ hp ht
  by_contra! hba
  nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hba)]

/-- The lift and the sphere bound reduce local uniqueness to the radial
bounds inside and on the edge ball. -/
theorem strict_local_max_of_radial_bounds {D : Set EdgeVector} {f : EdgeVector → ℝ}
    (hf : ConcaveOn ℝ D f) (h : OverlapVector) (hm : ZeroMargins h)
    (hclose : ∀ v, |h v| ≤ (1 / 10000000 : ℝ)) (hlift : liftedEdges h ∈ D)
    (hliftBound : f uniformEdges - (7 : ℝ) * (45 / 100000000000000) ≤ f (liftedEdges h))
    (hsphere : ∀ p ∈ D, distanceSq p uniformEdges = (1 / 10000000000 : ℝ) →
      f p ≤ f uniformEdges - (1 / 8 : ℝ) * (1 / 10000000000))
    (hinterior : ∀ p ∈ D, distanceSq p uniformEdges ≤ (1 / 10000000000 : ℝ) →
      p ≠ uniformEdges → f p < f uniformEdges) :
    ∀ p ∈ D, p ≠ uniformEdges → f p < f uniformEdges := by
  intro p hp hne
  by_cases hp' : distanceSq p uniformEdges ≤ 1 / 10000000000
  · exact hinterior p hp hp' hne
  · have hin := (liftedEdges_distance h hm hclose).trans_lt
      (by norm_num : (45 / 100000000000000 : ℝ) < 1 / 10000000000)
    have hbelow (b) (hb : b ∈ D) (hs : distanceSq b uniformEdges = 1 / 10000000000) :
        f b < f (liftedEdges h) := by
      linarith [hsphere b hb hs, liftLoss_lt_sphereLoss]
    have hpbelow := sphere_exclusion hf hlift hp hin (lt_of_not_ge hp') hbelow
    by_cases hcenter : liftedEdges h = uniformEdges
    · simpa only [hcenter] using hpbelow
    · exact hpbelow.trans (hinterior _ hlift hin.le hcenter)

end QEDE060.LocalPeakGeometry
