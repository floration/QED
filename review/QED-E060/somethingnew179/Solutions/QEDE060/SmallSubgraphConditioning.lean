import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-space small-subgraph conditioning

A finite set of observed cycle-count cells gives a predictor for a
normalised count. Its square error is determined by the ordinary cell masses,
the tilted cell masses, and the second moment. Only the cells with positive
predictor enter the final probability bound.
-/

namespace OpenProblems.QEDE060

open Filter

universe u v

/-- A probability law supported on a finite sample space. -/
structure FiniteExperiment where
  Outcome : Type u
  [finiteOutcome : Fintype Outcome]
  mass : Outcome → ℝ
  mass_nonneg : ∀ x, 0 ≤ mass x
  sum_mass : ∑ x, mass x = 1

attribute [instance] FiniteExperiment.finiteOutcome

namespace FiniteExperiment

variable (E : FiniteExperiment.{u})

def mean (f : E.Outcome → ℝ) : ℝ := ∑ x, E.mass x * f x

noncomputable def on (p : E.Outcome → Prop) (f : E.Outcome → ℝ) : ℝ :=
  open Classical in E.mean fun x => if p x then f x else 0

noncomputable def probability (p : E.Outcome → Prop) : ℝ := E.on p fun _ => 1

theorem on_congr {p q : E.Outcome → Prop} (h : ∀ x, p x ↔ q x) (f : E.Outcome → ℝ) :
    E.on p f = E.on q f := by
  have hp : p = q := funext fun x => propext (h x)
  rw [hp]

theorem probability_nonneg (p : E.Outcome → Prop) : 0 ≤ E.probability p := by
  classical
  unfold probability on mean
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (E.mass_nonneg x)
  change 0 ≤ if p x then (1 : ℝ) else 0
  split <;> norm_num

variable {ι : Type v}

noncomputable def predictor (z : E.Outcome → ι) (s : Finset ι) (w : ι → ℝ)
    (x : E.Outcome) : ℝ :=
  open Classical in if z x ∈ s then w (z x) else 0

private theorem mean_mul_predictor (z : E.Outcome → ι) (s : Finset ι) (w : ι → ℝ)
    (Y : E.Outcome → ℝ) :
    E.mean (fun x => Y x * E.predictor z s w x) =
      ∑ c ∈ s, w c * E.on (fun x => z x = c) Y := by
  classical
  unfold on mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : z x ∈ s
  · rw [predictor, if_pos hx, Finset.sum_eq_single (z x)]
    · rw [if_pos rfl]
      ring
    · intro c _ hc
      rw [if_neg (Ne.symm hc)]
      ring
    · exact fun hn => False.elim (hn hx)
  · rw [predictor, if_neg hx, mul_zero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    have hc' : z x ≠ c := fun eq => hx (eq ▸ hc)
    rw [if_neg hc']
    ring

private theorem sum_cell_probabilities (z : E.Outcome → ι) (g : Finset ι) :
    E.probability (fun x => z x ∈ g) = ∑ c ∈ g, E.probability (fun x => z x = c) := by
  classical
  simpa only [probability, one_mul, predictor, on] using
    E.mean_mul_predictor z g (fun _ => 1) (fun _ => 1)

private theorem predictor_sq (z : E.Outcome → ι) (s : Finset ι) (w : ι → ℝ) (x : E.Outcome) :
    E.predictor z s (fun c => w c ^ 2) x = (E.predictor z s w x) ^ 2 := by
  classical
  by_cases h : z x ∈ s <;> simp [predictor,h]

/-- The finite predictor error uses only ordinary and tilted cell masses. -/
theorem square_error (z : E.Outcome → ι) (s : Finset ι) (w : ι → ℝ)
    (Y : E.Outcome → ℝ) :
    E.mean (fun x => (Y x - E.predictor z s w x)^2) =
      E.mean (fun x => Y x^2) - 2 * (∑ c ∈ s, w c * E.on (fun x => z x = c) Y) +
        ∑ c ∈ s, w c^2 * E.probability (fun x => z x = c) := by
  have hsq :
      E.mean (fun x => (E.predictor z s w x)^2) =
        ∑ c ∈ s, w c^2 * E.probability (fun x => z x = c) := by
    have h := E.mean_mul_predictor z s (fun c => w c^2) (fun _ => 1)
    simpa only [one_mul, probability, E.predictor_sq z s w] using h
  calc
    _ = ∑ x, (E.mass x * Y x^2 - 2 * (E.mass x * (Y x * E.predictor z s w x)) +
        E.mass x * (E.predictor z s w x)^2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = E.mean (fun x => Y x^2) - 2 * E.mean (fun x => Y x * E.predictor z s w x) +
        E.mean (fun x => (E.predictor z s w x)^2) := by
      simp only [mean, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [E.mean_mul_predictor z s w Y, hsq]

/-- On cells with predictor at least t, a zero count costs at least t squared. -/
theorem failure_le (z : E.Outcome → ι) (s g : Finset ι) (w : ι → ℝ)
    (Y : E.Outcome → ℝ) (event : E.Outcome → Prop) {t : ℝ} (ht : 0 < t)
    (hg : g ⊆ s) (hmin : ∀ c ∈ g, t ≤ w c) (hgood : ∀ x, z x ∈ g → event x) :
    E.probability (fun x => event x ∧ Y x = 0) ≤
      E.probability event - (∑ c ∈ g, E.probability (fun x => z x = c)) +
        E.mean (fun x => (Y x - E.predictor z s w x)^2) / t^2 := by
  classical
  rw [← E.sum_cell_probabilities z g]
  unfold probability on mean
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_assoc, ← mul_sub, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (E.mass_nonneg x)
  change (if event x ∧ Y x = 0 then (1 : ℝ) else 0) ≤
    (if event x then 1 else 0) - (if z x ∈ g then 1 else 0) +
      (Y x - E.predictor z s w x)^2 / t^2
  have hn : 0 ≤ (Y x - E.predictor z s w x)^2 / t^2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hx : z x ∈ g
  · have he := hgood x hx
    by_cases hz : Y x = 0
    · simp only [hx, he, hz, and_self, if_true, sub_self, zero_add, zero_sub, neg_sq]
      rw [predictor, if_pos (hg hx), le_div_iff₀ (sq_pos_of_pos ht), one_mul]
      exact pow_le_pow_left₀ ht.le (hmin _ hx) 2
    · simp only [hx, he, hz, and_false, if_false, if_true, sub_self, zero_add]
      exact hn
  · by_cases he : event x
    · simp only [hx, he, true_and, if_false, if_true, sub_zero]
      split <;> linarith
    · simp only [hx, he, false_and, if_false, sub_self, zero_add]
      exact hn

end FiniteExperiment

open scoped Topology

/-- Conditioning from finite-cell distributional limits and a second moment upper bound. -/
theorem tendsto_failure_of_cell_approximations
    (E : ℕ → FiniteExperiment.{u}) (Cell : ℕ → Type v)
    (z : ∀ k n, (E n).Outcome → Cell k) (Y : ∀ n, (E n).Outcome → ℝ)
    (event : ∀ n, (E n).Outcome → Prop)
    (p w : ∀ k, Cell k → ℝ) (U V : ℝ)
    (hEvent : Tendsto (fun n => (E n).probability (event n)) atTop (𝓝 U))
    (hMass : ∀ k c, Tendsto (fun n => (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (p k c)))
    (hTilt : ∀ k c, Tendsto (fun n => (E n).on (fun x => z k n x = c) (Y n))
      atTop (𝓝 (w k c * p k c)))
    (hSecond : ∀ a > V, ∀ᶠ n in atTop, (E n).mean (fun x => Y n x ^ 2) < a)
    (hApprox : ∀ ε > 0, ∃ (k : ℕ) (s g : Finset (Cell k)) (t : ℝ),
      0 < t ∧ g ⊆ s ∧ (∀ c ∈ g, t ≤ w k c) ∧ (∀ n x, z k n x ∈ g → event n x) ∧
      U - (∑ c ∈ g, p k c) < ε ∧ V - (∑ c ∈ s, w k c ^ 2 * p k c) < ε * t ^ 2) :
    Tendsto (fun n => (E n).probability (fun x => event n x ∧ Y n x = 0)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
      ha.trans_le ((E n).probability_nonneg _), fun ε hε => ?_⟩
  obtain ⟨k,s,g,t,ht,hgs,hmin,hgood,hg,hs⟩ := hApprox (ε / 4) (by linarith)
  let a := V + ε / 4 * t ^ 2
  have ha : V < a := by
    unfold a
    linarith [mul_pos (show 0 < ε / 4 by linarith) (sq_pos_of_pos ht)]
  have hgsum : Tendsto (fun n => ∑ c ∈ g, (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (∑ c ∈ g, p k c)) := tendsto_finsetSum _ (fun c _ => hMass k c)
  have hssum : Tendsto (fun n => ∑ c ∈ s, w k c ^ 2 * (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (∑ c ∈ s, w k c ^ 2 * p k c)) :=
    tendsto_finsetSum _ (fun c _ => tendsto_const_nhds.mul (hMass k c))
  have htsum : Tendsto (fun n => ∑ c ∈ s, w k c * (E n).on (fun x => z k n x = c) (Y n))
      atTop (𝓝 (∑ c ∈ s, w k c ^ 2 * p k c)) := by
    apply tendsto_finsetSum _
    intro c _
    simpa only [pow_two, mul_assoc] using tendsto_const_nhds.mul (hTilt k c)
  let bound (n : ℕ) := (E n).probability (event n) -
      (∑ c ∈ g, (E n).probability (fun x => z k n x = c)) +
      (a - 2 * (∑ c ∈ s, w k c * (E n).on (fun x => z k n x = c) (Y n)) +
        ∑ c ∈ s, w k c ^ 2 * (E n).probability (fun x => z k n x = c)) / t^2
  have hlim : Tendsto bound atTop
      (𝓝 (U - (∑ c ∈ g, p k c) + (a - (∑ c ∈ s, w k c ^ 2 * p k c)) / t^2)) := by
    have hnum := ((tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul htsum)).add hssum
    have h := (hEvent.sub hgsum).add (hnum.div_const (t^2))
    convert h using 2
    ring
  have hlt : U - (∑ c ∈ g, p k c) + (a - (∑ c ∈ s, w k c ^ 2 * p k c)) / t^2 < ε := by
    have hquot : (a - (∑ c ∈ s, w k c ^ 2 * p k c)) / t^2 < ε / 2 := by
      apply (div_lt_iff₀ (sq_pos_of_pos ht)).mpr
      unfold a
      linarith
    linarith
  filter_upwards [hSecond a ha, (tendsto_order.mp hlim).2 ε hlt] with n hn hbound
  apply lt_of_le_of_lt _ hbound
  have hfailure := (E n).failure_le (z k n) s g (w k) (Y n) (event n) ht hgs hmin (hgood n)
  rw [(E n).square_error] at hfailure
  apply hfailure.trans
  unfold bound
  gcongr

open Classical in
/-- A bounded inverse moment keeps the small positive predictors from carrying much mass. -/
theorem tendsto_failure_of_cell_moments
    (E : ℕ → FiniteExperiment.{u}) (Cell : ℕ → Type v)
    (z : ∀ k n, (E n).Outcome → Cell k) (Y : ∀ n, (E n).Outcome → ℝ)
    (event : ∀ n, (E n).Outcome → Prop) (allowed : ∀ k, Cell k → Prop)
    (p w : ∀ k, Cell k → ℝ) (U V M : ℝ)
    (hEvent : Tendsto (fun n => (E n).probability (event n)) atTop (𝓝 U))
    (hMass : ∀ k c, Tendsto (fun n => (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (p k c)))
    (hTilt : ∀ k c, Tendsto (fun n => (E n).on (fun x => z k n x = c) (Y n))
      atTop (𝓝 (w k c * p k c)))
    (hSecond : ∀ a > V, ∀ᶠ n in atTop, (E n).mean (fun x => Y n x ^ 2) < a)
    (hAllowed : ∀ k n x, allowed k (z k n x) → event n x)
    (hp : ∀ k c, 0 ≤ p k c) (hw : ∀ k c, allowed k c → 0 < w k c) (hM : 0 ≤ M)
    (hTotal : ∀ k, HasSum (fun c => if allowed k c then p k c else 0) U)
    (hSquare : ∀ k, Summable (fun c => w k c ^ 2 * p k c))
    (hSquareLim : Tendsto (fun k => ∑' c, w k c ^ 2 * p k c) atTop (𝓝 V))
    (hInverse : ∀ k (s : Finset (Cell k)), (∀ c ∈ s, allowed k c) →
      (∑ c ∈ s, p k c / w k c) ≤ M) :
    Tendsto (fun n => (E n).probability (fun x => event n x ∧ Y n x = 0)) atTop (𝓝 0) := by
  apply tendsto_failure_of_cell_approximations E Cell z Y event p w U V hEvent hMass hTilt hSecond
  intro ε hε
  let t := ε / (4 * (M + 1))
  have hdenom : 0 < 4 * (M + 1) := by linarith
  have ht : 0 < t := div_pos hε hdenom
  have htM : t * M ≤ ε / 4 := by
    have hte : t * (4 * (M + 1)) = ε := div_mul_cancel₀ _ (ne_of_gt hdenom)
    nlinarith [ht.le]
  have hk : ∃ k, V - ε * t ^ 2 < ∑' c, w k c ^ 2 * p k c := by
    apply ((tendsto_order.mp hSquareLim).1 _ ?_).exists
    exact sub_lt_self _ (mul_pos hε (sq_pos_of_pos ht))
  obtain ⟨k,hk⟩ := hk
  have hmass : Tendsto (fun s : Finset (Cell k) => ∑ c ∈ s, if allowed k c then p k c else 0)
      atTop (𝓝 U) := hTotal k
  have hsq : Tendsto (fun s : Finset (Cell k) => ∑ c ∈ s, w k c ^ 2 * p k c)
      atTop (𝓝 (∑' c, w k c ^ 2 * p k c)) := (hSquare k).hasSum
  obtain ⟨s,hs₁,hs₂⟩ := (((tendsto_order.mp hmass).1 (U - ε / 2) (by linarith)).and
    ((tendsto_order.mp hsq).1 (V - ε * t ^ 2) hk)).exists
  let sAllowed := s.filter (allowed k)
  let g := sAllowed.filter (fun c => t ≤ w k c)
  let bad := sAllowed.filter (fun c => ¬ t ≤ w k c)
  have hover : ∑ c ∈ g, p k c + ∑ c ∈ bad, p k c = ∑ c ∈ s, if allowed k c then p k c else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_filter_add_sum_filter_not sAllowed (fun c => t ≤ w k c) (p k)
  have hbadAllowed (c : Cell k) (hc : c ∈ bad) : allowed k c :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
  have hbad : ∑ c ∈ bad, p k c ≤ t * M := by
    calc
      _ ≤ ∑ c ∈ bad, t * (p k c / w k c) := by
        apply Finset.sum_le_sum
        intro c hc
        have hwt : w k c < t := lt_of_not_ge (Finset.mem_filter.mp hc).2
        have hpos := hw k c (hbadAllowed c hc)
        calc
          p k c = w k c * (p k c / w k c) := by
            rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]
          _ ≤ _ := mul_le_mul_of_nonneg_right hwt.le (div_nonneg (hp k c) hpos.le)
      _ = t * ∑ c ∈ bad, p k c / w k c := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hInverse k bad hbadAllowed) ht.le
  refine ⟨k,s,g,t,ht, Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    fun _ hc => (Finset.mem_filter.mp hc).2, fun n x hx =>
      hAllowed k n x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, ?_, ?_⟩
  · linarith
  · linarith

end OpenProblems.QEDE060
