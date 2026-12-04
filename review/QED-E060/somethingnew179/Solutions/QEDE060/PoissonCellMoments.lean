import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Solutions.QEDE060.SmallSubgraphConditioning

/-!
# Poisson cell weights for small-subgraph conditioning

The likelihood ratio for a change of Poisson mean from a to a(1+d)
has an explicit second moment. Its inverse moment controls the mass
of cells where the ratio is small.
-/

namespace OpenProblems.QEDE060.PoissonCells

open Filter
open scoped Nat Topology

noncomputable def poisson (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a) * (a ^ n / n !)

noncomputable def tilt (a d : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a * d) * (1 + d) ^ n

theorem poisson_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poisson a n := by
  unfold poisson
  positivity

theorem tilt_pos (a : ℝ) {d : ℝ} (hd : 0 < 1 + d) (n : ℕ) : 0 < tilt a d n := by
  unfold tilt
  positivity

theorem changed_mean (a d : ℝ) (n : ℕ) : tilt a d n * poisson a n = poisson (a * (1 + d)) n := by
  unfold poisson tilt
  rw [mul_pow, show -(a * (1 + d)) = -a * d + -a by ring, Real.exp_add]
  ring

private theorem hasSum_scaled (a q : ℝ) :
    HasSum (fun n => q ^ n * poisson a n) (Real.exp (a * (q - 1))) := by
  have hexp : HasSum (fun n : ℕ => (a * q)^n / (n ! : ℝ)) (Real.exp (a * q)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hexp.mul_left (Real.exp (-a))
  have hf : (fun n => q ^ n * poisson a n) =
      (fun n : ℕ => Real.exp (-a) * ((a * q)^n / (n ! : ℝ))) := by
    funext n
    unfold poisson
    rw [mul_pow]
    ring
  rw [hf, show a * (q - 1) = -a + a * q by ring, Real.exp_add]
  exact h

theorem hasSum_poisson (a : ℝ) : HasSum (poisson a) 1 := by
  simpa using hasSum_scaled a 1

theorem hasSum_second (a d : ℝ) :
    HasSum (fun n => (tilt a d n)^2 * poisson a n) (Real.exp (a * d^2)) := by
  have h := (hasSum_scaled a ((1 + d)^2)).mul_left ((Real.exp (-a * d))^2)
  have hf : (fun n => (tilt a d n)^2 * poisson a n) =
      (fun n => (Real.exp (-a * d))^2 * (((1 + d)^2)^n * poisson a n)) := by
    funext n
    simp only [tilt, mul_pow, ← pow_mul, mul_comm n, mul_assoc]
  have he : Real.exp (a * d^2) = (Real.exp (-a * d))^2 * Real.exp (a * ((1+d)^2 - 1)) := by
    rw [show (Real.exp (-a * d))^2 = Real.exp ((-a * d) + (-a * d)) by rw [Real.exp_add, pow_two],
      ← Real.exp_add]
    congr 1
    ring
  rw [hf, he]
  exact h

theorem hasSum_inverse (a d : ℝ) (hd : 1 + d ≠ 0) :
    HasSum (fun n => poisson a n / tilt a d n) (Real.exp (a * d^2 / (1 + d))) := by
  have h := (hasSum_scaled a (1 + d)⁻¹).mul_left (Real.exp (a * d))
  have hf : (fun n => poisson a n / tilt a d n) =
      (fun n => Real.exp (a * d) * ((1 + d)⁻¹ ^n * poisson a n)) := by
    funext n
    simp only [tilt, div_eq_mul_inv, mul_inv, inv_pow, ← Real.exp_neg, neg_mul, neg_neg]
    ring
  have he : a * d^2 / (1 + d) = a * d + a * ((1 + d)⁻¹ - 1) := by
    field_simp
    ring
  rw [hf, he, Real.exp_add]
  exact h

private theorem hasSum_mul_prod {A B : Type*} {f : A → ℝ} {g : B → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    HasSum (fun xy : A × B => f xy.1 * g xy.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf₀ hg₀)

/-- Products of nonnegative one-coordinate masses over a finite vector. -/
theorem hasSum_vector_product {k : ℕ} (f : Fin k → ℕ → ℝ) (a : Fin k → ℝ)
    (h₀ : ∀ i n, 0 ≤ f i n) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : Fin k → ℕ => ∏ i, f i (x i)) (∏ i, a i) := by
  induction k with
  | zero =>
    let : Unique (Fin 0 → ℕ) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext (fun i => Fin.elim0 i)⟩
    simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    apply e.hasSum_iff.mp
    have htail := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => h₀ i.succ)
      (fun i => h i.succ)
    have htail₀ (x : Fin k → ℕ) : 0 ≤ ∏ i, f i.succ (x i) :=
      Finset.prod_nonneg (fun i _ => h₀ i.succ _)
    simpa [e, Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using
      hasSum_mul_prod (h 0) htail (h₀ 0) htail₀

/-- Loop count, double-edge count, and a finite vector of longer cycle counts. -/
abbrev Cell (k : ℕ) := ℕ × ℕ × (Fin k → ℕ)

def allowed {k : ℕ} (x : Cell k) : Prop := x.1 = 0 ∧ x.2.1 = 0

instance {k : ℕ} (x : Cell k) : Decidable (allowed x) :=
  inferInstanceAs (Decidable (x.1 = 0 ∧ x.2.1 = 0))

noncomputable def cellMass (a b : ℝ) (rate : ℕ → ℝ) (k : ℕ) (x : Cell k) : ℝ :=
  poisson a x.1 * (poisson b x.2.1 * ∏ i : Fin k, poisson (rate i) (x.2.2 i))

noncomputable def cellTilt (a b d : ℝ) (rate δ : ℕ → ℝ) (k : ℕ) (x : Cell k) : ℝ :=
  tilt a (-1) x.1 * (tilt b d x.2.1 * ∏ i : Fin k, tilt (rate i) (δ i) (x.2.2 i))

private theorem hasSum_triple {A B C : Type*} {f : A → ℝ} {g : B → ℝ} {h : C → ℝ}
    {a b c : ℝ} (hf : HasSum f a) (hg : HasSum g b) (hh : HasSum h c)
    (f₀ : ∀ x, 0 ≤ f x) (g₀ : ∀ y, 0 ≤ g y) (h₀ : ∀ z, 0 ≤ h z) :
    HasSum (fun xyz : A × B × C => f xyz.1 * (g xyz.2.1 * h xyz.2.2)) (a * (b * c)) :=
  hasSum_mul_prod hf (hasSum_mul_prod hg hh g₀ h₀) f₀ fun x => mul_nonneg (g₀ x.1) (h₀ x.2)

private def atZero (f : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then f n else 0

private theorem hasSum_atZero (f : ℕ → ℝ) : HasSum (atZero f) (f 0) := by
  refine hasSum_ite_eq 0 (f 0) |>.congr_fun ?_
  intro n
  by_cases hn : n = 0 <;> simp [atZero, hn]

private theorem atZero_nonneg {f : ℕ → ℝ} (hf : 0 ≤ f 0) (n : ℕ) : 0 ≤ atZero f n := by
  by_cases hn : n = 0 <;> simp [atZero, hn, hf]

theorem cellMass_nonneg {a b : ℝ} {rate : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRate : ∀ i, 0 ≤ rate i) {k : ℕ} (x : Cell k) : 0 ≤ cellMass a b rate k x :=
  mul_nonneg (poisson_nonneg ha _) <| mul_nonneg (poisson_nonneg hb _) <|
    Finset.prod_nonneg fun i _ => poisson_nonneg (hRate i) _

theorem cellTilt_pos {a b d : ℝ} {rate δ : ℕ → ℝ} (hδ : ∀ i, 0 < 1 + δ i)
    {k : ℕ} {x : Cell k} (hx : allowed x) : 0 < cellTilt a b d rate δ k x := by
  rcases hx with ⟨hx₁,hx₂⟩
  unfold cellTilt
  rw [hx₁,hx₂]
  simp only [tilt, pow_zero, mul_one]
  apply mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) _)
  exact Finset.prod_pos fun i _ => mul_pos (Real.exp_pos _) (pow_pos (hδ _) _)

theorem hasSum_allowedMass {a b : ℝ} {rate : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRate : ∀ i, 0 ≤ rate i) (k : ℕ) :
    HasSum (fun x : Cell k => if allowed x then cellMass a b rate k x else 0)
      (poisson a 0 * poisson b 0) := by
  have htail := hasSum_vector_product (fun i : Fin k => poisson (rate i)) (fun _ => 1)
    (fun i => poisson_nonneg (hRate i)) (fun i => hasSum_poisson (rate i))
  have htail₀ (x : Fin k → ℕ) : 0 ≤ ∏ i : Fin k, poisson (rate i) (x i) :=
    Finset.prod_nonneg fun i _ => poisson_nonneg (hRate i) _
  simp only [Finset.prod_const_one] at htail
  have h := hasSum_triple (hasSum_atZero (poisson a)) (hasSum_atZero (poisson b)) htail
    (atZero_nonneg (poisson_nonneg ha _)) (atZero_nonneg (poisson_nonneg hb _)) htail₀
  simp only [mul_one] at h
  refine h.congr_fun ?_
  intro x
  by_cases h₁ : x.1 = 0 <;> by_cases h₂ : x.2.1 = 0 <;> simp [atZero, allowed, cellMass, h₁,h₂]

theorem hasSum_cellSecond {a b d : ℝ} {rate δ : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRate : ∀ i, 0 ≤ rate i) (k : ℕ) :
    HasSum (fun x : Cell k => (cellTilt a b d rate δ k x)^2 * cellMass a b rate k x)
      (Real.exp (a + b * d^2 + ∑ i : Fin k, rate i * δ i ^ 2)) := by
  have hnonneg {c : ℝ} (hc : 0 ≤ c) (e : ℝ) (n : ℕ) : 0 ≤ (tilt c e n)^2 * poisson c n :=
    mul_nonneg (sq_nonneg _) (poisson_nonneg hc _)
  have htail := hasSum_vector_product
    (fun (i : Fin k) n => (tilt (rate i) (δ i) n)^2 * poisson (rate i) n)
    (fun i => Real.exp (rate i * δ i^2)) (fun i => hnonneg (hRate i) _) (fun _ => hasSum_second _ _)
  have htail₀ (x : Fin k → ℕ) :
      0 ≤ ∏ i : Fin k, (tilt (rate i) (δ i) (x i))^2 * poisson (rate i) (x i) :=
    Finset.prod_nonneg fun i _ => hnonneg (hRate i) _ _
  have h := hasSum_triple (hasSum_second a (-1)) (hasSum_second b d) htail
    (hnonneg ha _) (hnonneg hb _) htail₀
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add,
    show a * (-1 : ℝ)^2 + (b * d^2 + ∑ i : Fin k, rate i * δ i ^ 2) =
      a + b * d^2 + ∑ i : Fin k, rate i * δ i ^ 2 by ring] at h
  refine h.congr_fun ?_
  intro x
  unfold cellTilt cellMass
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  ring

theorem hasSum_allowedInverse {a b d : ℝ} {rate δ : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRate : ∀ i, 0 ≤ rate i) (hδ : ∀ i, 0 < 1 + δ i) (k : ℕ) :
    HasSum (fun x : Cell k => if allowed x then cellMass a b rate k x / cellTilt a b d rate δ k x else 0)
      ((poisson a 0 / tilt a (-1) 0) * ((poisson b 0 / tilt b d 0) *
        Real.exp (∑ i : Fin k, rate i * δ i^2 / (1 + δ i)))) := by
  have hnonneg (i n : ℕ) : 0 ≤ poisson (rate i) n / tilt (rate i) (δ i) n :=
    div_nonneg (poisson_nonneg (hRate i) _) (tilt_pos _ (hδ i) _).le
  have hzero (c e : ℝ) : 0 < tilt c e 0 := by simp [tilt, Real.exp_pos]
  have htail := hasSum_vector_product
    (fun (i : Fin k) n => poisson (rate i) n / tilt (rate i) (δ i) n)
    (fun i => Real.exp (rate i * δ i^2 / (1 + δ i))) (fun i => hnonneg i)
    (fun i => hasSum_inverse _ _ (ne_of_gt (hδ i)))
  have htail₀ (x : Fin k → ℕ) :
      0 ≤ ∏ i : Fin k, poisson (rate i) (x i) / tilt (rate i) (δ i) (x i) :=
    Finset.prod_nonneg fun i _ => hnonneg i _
  have h := hasSum_triple (hasSum_atZero (fun n => poisson a n / tilt a (-1) n))
    (hasSum_atZero (fun n => poisson b n / tilt b d n)) htail
    (atZero_nonneg (div_nonneg (poisson_nonneg ha _) (hzero a _).le))
    (atZero_nonneg (div_nonneg (poisson_nonneg hb _) (hzero b _).le)) htail₀
  rw [← Real.exp_sum] at h
  refine h.congr_fun ?_
  intro x
  by_cases h₁ : x.1 = 0 <;> by_cases h₂ : x.2.1 = 0 <;>
    simp [atZero, allowed, cellMass, cellTilt, h₁,h₂, Finset.prod_div_distrib, div_mul_div_comm]

universe u

/-- Conditioning specialized to the two forbidden cycle counts of a simple configuration. -/
theorem tendsto_failure_and_event
    (E : ℕ → FiniteExperiment.{u}) (z : ∀ k n, (E n).Outcome → Cell k)
    (Y : ∀ n, (E n).Outcome → ℝ) (event : ∀ n, (E n).Outcome → Prop)
    (a b d : ℝ) (rate δ : ℕ → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hRate : ∀ i, 0 ≤ rate i)
    {r : ℝ} (hr : 0 < r) (hδ : ∀ i, r ≤ 1 + δ i)
    (hSeries : Summable (fun i => rate i * δ i ^ 2))
    (hObs : ∀ k n x, allowed (z k n x) ↔ event n x)
    (hMass : ∀ k c, Tendsto (fun n => (E n).probability (fun x => z k n x = c))
      atTop (𝓝 (cellMass a b rate k c)))
    (hTilt : ∀ k c, Tendsto (fun n => (E n).on (fun x => z k n x = c) (Y n))
      atTop (𝓝 (cellTilt a b d rate δ k c * cellMass a b rate k c)))
    (hSecond : ∀ C > Real.exp (a + b * d^2 + ∑' i, rate i * δ i^2),
      ∀ᶠ n in atTop, (E n).mean (fun x => Y n x ^ 2) < C) :
    Tendsto (fun n => (E n).probability (fun x => event n x ∧ Y n x = 0)) atTop (𝓝 0) ∧
      Tendsto (fun n => (E n).probability (event n)) atTop (𝓝 (poisson a 0 * poisson b 0)) := by
  classical
  have hEvent : Tendsto (fun n => (E n).probability (event n)) atTop
      (𝓝 (poisson a 0 * poisson b 0)) := by
    let c : Cell 0 := (0,0,fun _ => 0)
    have hEquiv (n : ℕ) (x : (E n).Outcome) : event n x ↔ z 0 n x = c := by
      rw [← hObs 0 n x]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Prod.ext h₁ (Prod.ext h₂ (funext fun i => Fin.elim0 i))
      · intro h
        rw [h]
        exact ⟨rfl,rfl⟩
    have hfun : (fun n => (E n).probability (event n)) =
        fun n => (E n).probability (fun x => z 0 n x = c) := by
      funext n
      exact (E n).on_congr (hEquiv n) _
    rw [hfun]
    simpa [c,cellMass] using hMass 0 c
  refine ⟨?_,hEvent⟩
  let S := ∑' i, rate i * δ i ^ 2
  let M := (poisson a 0 / tilt a (-1) 0) * ((poisson b 0 / tilt b d 0) * Real.exp (S/r))
  have htail : ∀ i, 0 < 1 + δ i := fun i => hr.trans_le (hδ i)
  have hzero (c e : ℝ) : 0 < tilt c e 0 := by simp [tilt, Real.exp_pos]
  have hpₐ : 0 ≤ poisson a 0 / tilt a (-1) 0 := div_nonneg (poisson_nonneg ha _) (hzero a _).le
  have hp_b : 0 ≤ poisson b 0 / tilt b d 0 := div_nonneg (poisson_nonneg hb _) (hzero b _).le
  have hM : 0 ≤ M := mul_nonneg hpₐ (mul_nonneg hp_b (Real.exp_pos _).le)
  have hsum_range (k : ℕ) : (∑ i : Fin k, rate i * δ i ^ 2) =
      ∑ i ∈ Finset.range k, rate i * δ i ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => rate i * δ i ^ 2) k
  refine tendsto_failure_of_cell_moments E Cell z Y event (fun _ x => allowed x)
    (cellMass a b rate) (cellTilt a b d rate δ) (poisson a 0 * poisson b 0)
      (Real.exp (a + b * d^2 + S)) M hEvent hMass hTilt ?_ ?_ ?_ ?_ hM ?_ ?_ ?_ ?_
  · exact hSecond
  · intro k n x hx
    exact (hObs k n x).mp hx
  · intro k x
    exact cellMass_nonneg ha hb hRate x
  · intro k x hx
    exact cellTilt_pos (a := a) (b := b) (d := d) (rate := rate) htail hx
  · intro k
    refine (hasSum_allowedMass ha hb hRate k).congr_fun ?_
    intro x
    by_cases hx : allowed x
    · simp only [if_pos hx]
    · simp only [if_neg hx]
  · intro k
    exact (hasSum_cellSecond (d := d) (δ := δ) ha hb hRate k).summable
  · have hSumFin : Tendsto (fun k => ∑ i : Fin k, rate i * δ i ^ 2) atTop (𝓝 S) := by
      simpa only [hsum_range] using hSeries.hasSum.tendsto_sum_nat
    have hFull : (fun k => ∑' c : Cell k, (cellTilt a b d rate δ k c)^2 * cellMass a b rate k c) =
        fun k => Real.exp (a + b * d^2 + ∑ i : Fin k, rate i * δ i ^ 2) :=
      funext fun k => (hasSum_cellSecond (d := d) (δ := δ) ha hb hRate k).tsum_eq
    rw [hFull]
    simpa only [Real.exp_eq_exp_ℝ] using ((tendsto_const_nhds (x := a+b*d^2)).add hSumFin).exp
  · intro k s hs
    have hsum : ∑ i : Fin k, rate i * δ i^2 / (1 + δ i) ≤ S / r := by
      calc
        _ ≤ ∑ i : Fin k, rate i * δ i^2 / r := Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_left (mul_nonneg (hRate i) (sq_nonneg _)) hr (hδ i)
        _ = (∑ i : Fin k, rate i * δ i^2) / r := by simp [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ _ := by
          rw [hsum_range]
          exact div_le_div_of_nonneg_right
            (hSeries.sum_le_tsum _ (fun i _ => mul_nonneg (hRate i) (sq_nonneg _))) hr.le
    let f (x : Cell k) := if allowed x then cellMass a b rate k x / cellTilt a b d rate δ k x else 0
    have hf := hasSum_allowedInverse (d := d) (δ := δ) ha hb hRate htail k
    have hf₀ (x : Cell k) : 0 ≤ f x := by
      by_cases hx : allowed x
      · simp only [f, if_pos hx]
        exact div_nonneg (cellMass_nonneg ha hb hRate _) (cellTilt_pos htail hx).le
      · simp [f,hx]
    calc
      _ = ∑ c ∈ s, f c := Finset.sum_congr rfl fun c hc => by simp [f,hs c hc]
      _ ≤ ∑' c, f c := hf.summable.sum_le_tsum _ (fun c _ => hf₀ c)
      _ = _ := hf.tsum_eq
      _ ≤ M := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hsum) hp_b) hpₐ

end OpenProblems.QEDE060.PoissonCells
