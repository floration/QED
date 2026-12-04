import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Solutions.QEDE060.LocalPeakGeometry

/-! From directional Hessian estimates to the radial bounds in the local proof. -/

namespace QEDE060.LocalPeakGeometry

open Set

/-- A stationary function with second derivative at most `-a` on the unit
interval falls by at least `a/2`. -/
theorem taylor_upper (g g' g'' : ℝ → ℝ) (a : ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hgg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hstationary : g' 0 = 0) (hupper : ∀ t ∈ Ioo (0 : ℝ) 1, g'' t ≤ -a) :
    g 1 ≤ g 0 - a / 2 := by
  have hfirst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => g' x + a * x) (g'' t + a) t := by
    simpa only [id_eq, mul_one] using (hgg t ht).fun_add ((hasDerivAt_id t).const_mul a)
  have hanti : AntitoneOn (fun t => g' t + a * t) (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (f' := fun t => g'' t + a)
    · exact fun t ht => (hfirst t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hfirst t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      linarith [hupper t ht]
  have hfirst_nonpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g' t + a * t ≤ 0 := by
    have ht₀ := hanti (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ht ht.1
    simpa only [hstationary, mul_zero, add_zero] using ht₀
  have hsecond (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => g x + (a / 2) * x ^ 2) (g' t + a * t) t := by
    have hq : HasDerivAt (fun x : ℝ => (a / 2) * x ^ 2) (a * t) t := by
      have hd : HasDerivAt (fun x : ℝ => (a / 2) * x ^ 2) ((a / 2) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (a / 2)
      rwa [show (a / 2) * (2 * t) = a * t by ring] at hd
    exact (hg t ht).fun_add hq
  have hanti₂ : AntitoneOn (fun t => g t + (a / 2) * t ^ 2) (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (f' := fun t => g' t + a * t)
    · exact fun t ht => (hsecond t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hsecond t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hfirst_nonpos t (interior_subset ht)
  have h := hanti₂ (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- The line from the uniform edge weights to the specified edge vector. -/
noncomputable def radialPath (p : EdgeVector) (t : ℝ) : EdgeVector :=
  fun e => uniformEdges e + t * (p e - uniformEdges e)

/-- Derivative and Hessian estimates on one radial line in the edge ball. -/
structure RadialCurvature (f : EdgeVector → ℝ) (p : EdgeVector) where
  first : ℝ → ℝ
  second : ℝ → ℝ
  firstHasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => f (radialPath p x)) (first t) t
  secondHasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt first (second t) t
  stationary : first 0 = 0
  lowerBound : ∀ t ∈ Ioo (0 : ℝ) 1, -(14 : ℝ) * distanceSq p uniformEdges ≤ second t
  upperBound : ∀ t ∈ Ioo (0 : ℝ) 1, second t ≤ -(1 / 4 : ℝ) * distanceSq p uniformEdges

/-- The directional bounds give a sandwich on the objective along each radius. -/
theorem RadialCurvature.objective_bounds {f : EdgeVector → ℝ} {p : EdgeVector}
    (h : RadialCurvature f p) :
    f uniformEdges - 7 * distanceSq p uniformEdges ≤ f p ∧
      f p ≤ f uniformEdges - (1 / 8 : ℝ) * distanceSq p uniformEdges := by
  let g := fun t => f (radialPath p t)
  have hzero : g 0 = f uniformEdges := congrArg f (by funext e; simp [radialPath])
  have hone : g 1 = f p := congrArg f (by funext e; simp [radialPath])
  have hu := taylor_upper g h.first h.second ((1 / 4 : ℝ) * distanceSq p uniformEdges)
    h.firstHasDeriv h.secondHasDeriv h.stationary (fun t ht => by linarith [h.upperBound t ht])
  have hl := taylor_upper (fun t => -g t) (fun t => -h.first t) (fun t => -h.second t)
    (-(14 : ℝ) * distanceSq p uniformEdges) (fun t ht => (h.firstHasDeriv t ht).neg)
    (fun t ht => (h.secondHasDeriv t ht).neg) (by rw [h.stationary, neg_zero])
    (fun t ht => by linarith [h.lowerBound t ht])
  rw [hzero, hone] at hu hl
  exact ⟨by linarith, by linarith⟩

/-- The upper Taylor estimate is strict away from the uniform edge vector. -/
theorem RadialCurvature.objective_strict {f : EdgeVector → ℝ} {p : EdgeVector}
    (h : RadialCurvature f p) (hne : p ≠ uniformEdges) : f p < f uniformEdges := by
  have hpos : 0 < distanceSq p uniformEdges := by
    have hex : ∃ e, p e ≠ uniformEdges e := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨e, he⟩ := hex
    unfold distanceSq
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr he)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (p j - uniformEdges j)) (Finset.mem_univ e))
  linarith [h.objective_bounds.2]

/-- Objective uniqueness on a concave overlap fiber follows from its radial
Hessian estimates and the explicit feasible edge lift. -/
theorem strict_local_max_of_radial_curvature {D : Set EdgeVector} {f : EdgeVector → ℝ}
    (hf : ConcaveOn ℝ D f) (h : OverlapVector) (hm : ZeroMargins h)
    (hclose : ∀ v, |h v| ≤ (1 / 10000000 : ℝ)) (hlift : liftedEdges h ∈ D)
    (hcurv : ∀ p ∈ D, distanceSq p uniformEdges ≤ (1 / 10000000000 : ℝ) → RadialCurvature f p) :
    ∀ p ∈ D, p ≠ uniformEdges → f p < f uniformEdges := by
  have hd := liftedEdges_distance h hm hclose
  have hball : distanceSq (liftedEdges h) uniformEdges ≤ (1 / 10000000000 : ℝ) :=
    hd.trans (by norm_num)
  apply strict_local_max_of_radial_bounds hf h hm hclose hlift
  · linarith [(hcurv _ hlift hball).objective_bounds.1]
  · intro p hp hboundary
    have hb := (hcurv p hp hboundary.le).objective_bounds.2
    rwa [hboundary] at hb
  · intro p hp hinside hne
    exact (hcurv p hp hinside).objective_strict hne

end QEDE060.LocalPeakGeometry
