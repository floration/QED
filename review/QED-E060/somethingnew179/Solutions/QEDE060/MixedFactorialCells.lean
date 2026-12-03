import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Solutions.QEDE060.PoissonCellMoments

/-!
# Mixed factorial moments determine Poisson cell limits

Use even binomial truncations for each coordinate of a cell. Their
pointwise errors admit a product bound in terms of other binomial
polynomials, so all bounds can be passed through mixed moment limits.
The argument allows nonnegative weights on the finite experiments.
-/

namespace OpenProblems.QEDE060.FactorialCells

open Filter
open scoped Nat Topology

private noncomputable def binomialLimit (rate : ℝ) (r : ℕ) : ℝ := rate^r / (r ! : ℝ)

private noncomputable def indicator (a x : ℕ) : ℝ := if x = a then 1 else 0

private noncomputable def upper (a x t : ℕ) : ℝ :=
  (x.choose a : ℝ) * ∑ j ∈ Finset.range (2*t+1), (-1 : ℝ)^j * ((x-a).choose j : ℝ)

private noncomputable def error (a x t : ℕ) : ℝ :=
  (x.choose a : ℝ) * ((x-a).choose (2*t) : ℝ)

private theorem choose_shift (a x j : ℕ) :
    (x.choose a : ℝ) * ((x-a).choose j : ℝ) = ((a+j).choose a : ℝ) * (x.choose (a+j) : ℝ) := by
  have h := Nat.choose_mul (n := x) (s := a) (k := a+j) (Nat.le_add_right a j)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast (h.symm.trans (mul_comm _ _))

private theorem alternating_succ (x r : ℕ) :
    (∑ j ∈ Finset.range (r+1), (-1 : ℝ)^j * ((x+1).choose j : ℝ)) =
      (-1 : ℝ)^r * (x.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := x) (m := r))

private theorem alternating_zero (r : ℕ) :
    (∑ j ∈ Finset.range (r+1), (-1 : ℝ)^j * ((0 : ℕ).choose j : ℝ)) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp
  · simp

private theorem upper_pointwise (a x t : ℕ) :
    indicator a x ≤ upper a x t ∧ upper a x t ≤ indicator a x + error a x t := by
  rcases lt_trichotomy x a with h | rfl | h
  · simp [indicator, upper, error, h.ne, Nat.choose_eq_zero_of_lt h]
  · simp only [indicator, upper, error, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
    rw [alternating_zero]
    constructor
    · exact le_rfl
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt h)
    unfold indicator upper error
    rw [if_neg h.ne', hr, alternating_succ, pow_mul]
    norm_num
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose (2*t) (Nat.le_succ r))
        (Nat.cast_nonneg _)⟩

private theorem at_nonneg (a x : ℕ) : 0 ≤ indicator a x := by unfold indicator; split <;> norm_num

private theorem at_le_choose (a x : ℕ) : indicator a x ≤ (x.choose a : ℝ) := by
  by_cases h : x = a
  · simp [indicator,h]
  · simp [indicator,h]

private theorem error_nonneg (a x t : ℕ) : 0 ≤ error a x t := by unfold error; positivity

private theorem upper_expand (a x t : ℕ) :
    upper a x t = ∑ j : Fin (2*t+1), ((-1 : ℝ)^j.val * ((a+j.val).choose a : ℝ)) *
      (x.choose (a+j.val) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((-1 : ℝ)^j * ((a+j).choose a : ℝ)) *
    (x.choose (a+j) : ℝ)), upper, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_left_comm, choose_shift, mul_left_comm]
  ring

private theorem choose_limit_shift (rate : ℝ) (a j : ℕ) :
    ((a+j).choose a : ℝ) * binomialLimit rate (a+j) =
      binomialLimit rate a * binomialLimit rate j := by
  have h : ((a+j).choose a : ℝ) * (a ! : ℝ) * (j ! : ℝ) = ((a+j)! : ℝ) := by
    exact_mod_cast (show (a+j).choose a * a ! * j ! = (a+j)! by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a j))
  unfold binomialLimit
  rw [pow_add]
  field_simp
  rw [← h]
  ring

private theorem prod_add_gap_mono {ι : Type*} (s : Finset ι) (I C B : ι → ℝ)
    (hI : ∀ j, 0 ≤ I j) (hIC : ∀ j, I j ≤ C j) (hB : ∀ j, 0 ≤ B j) :
    (∏ j ∈ s, (I j+B j)) - (∏ j ∈ s, I j) ≤
      (∏ j ∈ s, (C j+B j)) - (∏ j ∈ s, C j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    have hp : (∏ i ∈ s, (I i+B i)) ≤ ∏ i ∈ s, (C i+B i) :=
      Finset.prod_le_prod (fun i _ => add_nonneg (hI i) (hB i))
        fun i _ => add_le_add_left (hIC i) _
    have hgap : 0 ≤ (∏ i ∈ s, (I i+B i)) - ∏ i ∈ s, I i :=
      sub_nonneg.mpr (Finset.prod_le_prod (fun i _ => hI i)
        (fun i _ => le_add_of_nonneg_right (hB i)))
    have h1 := mul_le_mul_of_nonneg_left hp (hB j)
    have h2 := mul_le_mul (hIC j) ih hgap ((hI j).trans (hIC j))
    nlinarith

private theorem product_at {ι : Type*} [Fintype ι] (a x : ι → ℕ) :
    (∏ j, indicator (a j) (x j)) = open Classical in (if x = a then 1 else 0) := by
  classical
  by_cases h : x = a
  · simp [h,indicator]
  · have hdiff : ∃ j, x j ≠ a j := not_forall.mp (fun h' => h (funext h'))
    obtain ⟨j,hj⟩ := hdiff
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [indicator,hj])

private theorem product_bounds {ι : Type*} [Fintype ι] (a x : ι → ℕ) (t : ℕ) :
    (∏ j, indicator (a j) (x j)) ≤ (∏ j, upper (a j) (x j) t) ∧
      (∏ j, upper (a j) (x j) t) ≤ (∏ j, indicator (a j) (x j)) +
        ((∏ j, ((x j).choose (a j) + error (a j) (x j) t)) - ∏ j, ((x j).choose (a j) : ℝ)) := by
  let I j := indicator (a j) (x j)
  let C j := ((x j).choose (a j) : ℝ)
  let B j := error (a j) (x j) t
  have h (j : ι) := upper_pointwise (a j) (x j) t
  have hI (j : ι) := at_nonneg (a j) (x j)
  have hlo : (∏ j, I j) ≤ ∏ j, upper (a j) (x j) t :=
    Finset.prod_le_prod (fun j _ => hI j) (fun j _ => (h j).1)
  have hhi : (∏ j, upper (a j) (x j) t) ≤ ∏ j, (I j + B j) :=
    Finset.prod_le_prod (fun j _ => (hI j).trans (h j).1) (fun j _ => (h j).2)
  have hgap := prod_add_gap_mono Finset.univ I C B hI
    (fun j => at_le_choose (a j) (x j)) (fun j => error_nonneg (a j) (x j) t)
  exact ⟨hlo,by dsimp [I,C,B] at *; linarith⟩

universe u

variable {ι : Type*} [Fintype ι]

/-- The mixed falling-factorial moments of the weighted observation laws. -/
def MixedFactorialLimits (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ) (rate : ι → ℝ) : Prop :=
  ∀ r : ι → ℕ, Tendsto (fun n => (E n).mean fun x =>
    w n x * ∏ j, ((X n x j).descFactorial (r j) : ℝ)) atTop (𝓝 (∏ j, rate j ^ r j))

private def MixedBinomialLimits (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ) (rate : ι → ℝ) : Prop :=
  ∀ r : ι → ℕ, Tendsto (fun n => (E n).mean fun x =>
    w n x * ∏ j, ((X n x j).choose (r j) : ℝ)) atTop (𝓝 (∏ j, binomialLimit (rate j) (r j)))

open Classical in
private theorem mean_chooseCombinations {κ : Type*} [Fintype κ] (E : FiniteExperiment.{u})
    (X : E.Outcome → ι → ℕ) (w : E.Outcome → ℝ) (c : ι → κ → ℝ) (r : ι → κ → ℕ) :
    E.mean (fun x => w x * ∏ i, ∑ j, c i j * ((X x i).choose (r i j) : ℝ)) =
      ∑ g : ι → κ, (∏ i, c i (g i)) * E.mean (fun x => w x * ∏ i, ((X x i).choose (r i (g i)) : ℝ)) := by
  classical
  unfold FiniteExperiment.mean
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem tendsto_chooseCombinations {κ : Type*} [Fintype κ] (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ) (rate : ι → ℝ)
    (h : MixedBinomialLimits E X w rate) (c : ι → κ → ℝ) (r : ι → κ → ℕ) :
    Tendsto (fun n => (E n).mean (fun x => w n x * ∏ i, ∑ j, c i j * ((X n x i).choose (r i j) : ℝ)))
      atTop (𝓝 (∏ i, ∑ j, c i j * binomialLimit (rate i) (r i j))) := by
  classical
  simp_rw [mean_chooseCombinations, Fintype.prod_sum, Finset.prod_mul_distrib]
  exact tendsto_finsetSum _ (fun g _ => tendsto_const_nhds.mul (h fun i => r i (g i)))

private noncomputable def upperLimit (rate : ℝ) (a t : ℕ) : ℝ :=
  ∑ j : Fin (2*t+1), ((-1 : ℝ)^j.val * ((a+j.val).choose a : ℝ)) * binomialLimit rate (a+j.val)

private noncomputable def errorLimit (rate : ℝ) (a t : ℕ) : ℝ :=
  binomialLimit rate a * binomialLimit rate (2*t)

private theorem upperLimit_eq (rate : ℝ) (a t : ℕ) :
    upperLimit rate a t = binomialLimit rate a * ∑ j ∈ Finset.range (2*t+1), (-rate)^j / (j ! : ℝ) := by
  unfold upperLimit
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (-rate)^j / (j ! : ℝ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, choose_limit_shift, neg_pow]
  unfold binomialLimit
  ring

private theorem tendsto_upperMean (E : ℕ → FiniteExperiment.{u}) (X : ∀ n, (E n).Outcome → ι → ℕ)
    (w : ∀ n, (E n).Outcome → ℝ) (rate : ι → ℝ) (h : MixedBinomialLimits E X w rate)
    (a : ι → ℕ) (t : ℕ) :
    Tendsto (fun n => (E n).mean (fun x => w n x * ∏ i, upper (a i) (X n x i) t))
      atTop (𝓝 (∏ i, upperLimit (rate i) (a i) t)) := by
  simp_rw [upper_expand, upperLimit]
  exact tendsto_chooseCombinations E X w rate h
    (fun i (j : Fin (2*t+1)) => (-1 : ℝ)^j.val * ((a i+j.val).choose (a i) : ℝ))
    (fun i j => a i+j.val)

private theorem tendsto_plusErrorMean (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ) (rate : ι → ℝ)
    (h : MixedBinomialLimits E X w rate) (a : ι → ℕ) (t : ℕ) :
    Tendsto (fun n => (E n).mean (fun x => w n x * ∏ i, (((X n x i).choose (a i) : ℝ) + error (a i) (X n x i) t)))
      atTop (𝓝 (∏ i, (binomialLimit (rate i) (a i) + errorLimit (rate i) (a i) t))) := by
  classical
  have hr := tendsto_chooseCombinations E X w rate h
    (fun i (b : Bool) => if b then ((a i+2*t).choose (a i) : ℝ) else 1)
    (fun i b => if b then a i+2*t else a i)
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, one_mul] at hr
  simpa only [error, choose_shift, choose_limit_shift, errorLimit, add_comm] using hr

private theorem tendsto_upperLimit (rate : ℝ) (a : ℕ) :
    Tendsto (upperLimit rate a) atTop (𝓝 (PoissonCells.poisson rate a)) := by
  have hsum : HasSum (fun j : ℕ => (-rate)^j / (j ! : ℝ)) (Real.exp (-rate)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hindex : Tendsto (fun t : ℕ => 2*t+1) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m (hm : N ≤ m) => by omega)
  have h := (tendsto_const_nhds (x := binomialLimit rate a)).mul (hsum.tendsto_sum_nat.comp hindex)
  have hf : upperLimit rate a = fun t =>
      binomialLimit rate a * ∑ j ∈ Finset.range (2*t+1), (-rate)^j / (j ! : ℝ) :=
    funext (upperLimit_eq rate a)
  rw [hf]
  simpa only [Function.comp_def, PoissonCells.poisson, binomialLimit, mul_comm] using h

private theorem tendsto_errorLimit (rate : ℝ) (a : ℕ) :
    Tendsto (errorLimit rate a) atTop (𝓝 0) := by
  have hsum : Summable (fun j : ℕ => rate^j / (j ! : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp rate).summable
  have hindex : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun m (hm : N ≤ m) => by omega)
  have h := (tendsto_const_nhds (x := binomialLimit rate a)).mul (hsum.tendsto_atTop_zero.comp hindex)
  change Tendsto (fun t => errorLimit rate a t) atTop (𝓝 0)
  simpa only [Function.comp_def, errorLimit, binomialLimit, mul_zero] using h

private theorem weighted_bounds (E : FiniteExperiment.{u}) (X : E.Outcome → ι → ℕ)
    (w : E.Outcome → ℝ) (hw : ∀ x, 0 ≤ w x) (a : ι → ℕ) (t : ℕ) :
    let M (f : E.Outcome → ℝ) := E.mean (fun x => w x * f x)
    let app := M (fun x => ∏ i, upper (a i) (X x i) t)
    let rem := M (fun x => ∏ i, (((X x i).choose (a i) : ℝ) + error (a i) (X x i) t)) -
      M (fun x => ∏ i, ((X x i).choose (a i) : ℝ))
    E.on (fun x => X x = a) w ≤ app ∧ app ≤ E.on (fun x => X x = a) w + rem := by
  classical
  intro M app rem
  let I (x : E.Outcome) := ∏ i, indicator (a i) (X x i)
  let U (x : E.Outcome) := ∏ i, upper (a i) (X x i) t
  let C (x : E.Outcome) := ∏ i, ((X x i).choose (a i) : ℝ)
  let B (x : E.Outcome) := ∏ i, (((X x i).choose (a i) : ℝ) + error (a i) (X x i) t)
  have hOn : M I = E.on (fun x => X x = a) w := by
    unfold M I FiniteExperiment.mean FiniteExperiment.on
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : X x = a
    · simp [product_at,h]
    · simp [product_at,h]
  have hmono : Monotone M := by
    intro f g h
    unfold M FiniteExperiment.mean
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h x) (hw x)) (E.mass_nonneg x))
  have hlinear : M (fun x => I x + (B x - C x)) = M I + (M B - M C) := by
    unfold M FiniteExperiment.mean
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hOn]
  change M I ≤ M U ∧ M U ≤ M I + (M B - M C)
  refine ⟨hmono (fun x => (product_bounds a (X x) t).1), ?_⟩
  exact (hmono (fun x => (product_bounds a (X x) t).2)).trans_eq hlinear

private theorem tendsto_weighted_on_of_binomial (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ)
    (hw : ∀ n x, 0 ≤ w n x) (rate : ι → ℝ) (h : MixedBinomialLimits E X w rate) (a : ι → ℕ) :
    Tendsto (fun n => (E n).on (fun x => X n x = a) (w n)) atTop
      (𝓝 (∏ i, PoissonCells.poisson (rate i) (a i))) := by
  let y (n : ℕ) := (E n).on (fun x => X n x = a) (w n)
  let app (t n : ℕ) := (E n).mean (fun x => w n x * ∏ i, upper (a i) (X n x i) t)
  let rem (t n : ℕ) := (E n).mean (fun x => w n x *
      ∏ i, (((X n x i).choose (a i) : ℝ) + error (a i) (X n x i) t)) -
      (E n).mean (fun x => w n x * ∏ i, ((X n x i).choose (a i) : ℝ))
  let A (t : ℕ) := ∏ i, upperLimit (rate i) (a i) t
  let D (t : ℕ) := (∏ i, (binomialLimit (rate i) (a i) + errorLimit (rate i) (a i) t)) -
    (∏ i, binomialLimit (rate i) (a i))
  let P := ∏ i, PoissonCells.poisson (rate i) (a i)
  have hb (t n : ℕ) : y n ≤ app t n ∧ app t n ≤ y n + rem t n :=
    weighted_bounds (E n) (X n) (w n) (hw n) a t
  have hApp (t : ℕ) : Tendsto (app t) atTop (𝓝 (A t)) := tendsto_upperMean E X w rate h a t
  have hRem (t : ℕ) : Tendsto (rem t) atTop (𝓝 (D t)) :=
    (tendsto_plusErrorMean E X w rate h a t).sub (h a)
  have hA : Tendsto A atTop (𝓝 P) :=
    tendsto_finsetProd _ (fun i _ => tendsto_upperLimit (rate i) (a i))
  have hD : Tendsto D atTop (𝓝 0) := by
    have hprod : Tendsto (fun t => ∏ i, (binomialLimit (rate i) (a i) + errorLimit (rate i) (a i) t))
        atTop (𝓝 (∏ i, binomialLimit (rate i) (a i))) := by
      apply tendsto_finsetProd _
      intro i _
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_errorLimit (rate i) (a i))
    unfold D
    simpa only [sub_self] using hprod.sub (tendsto_const_nhds (x := ∏ i, binomialLimit (rate i) (a i)))
  change Tendsto y atTop (𝓝 P)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have hAD : Tendsto (fun t => A t - D t) atTop (𝓝 P) := by
      simpa only [sub_zero] using hA.sub hD
    obtain ⟨t,ht⟩ := ((tendsto_order.mp hAD).1 l hl).exists
    filter_upwards [(tendsto_order.mp ((hApp t).sub (hRem t))).1 l ht] with n hn
    exact hn.trans_le (sub_le_iff_le_add.mpr (hb t n).2)
  · intro r hr
    obtain ⟨t,ht⟩ := ((tendsto_order.mp hA).2 r hr).exists
    filter_upwards [(tendsto_order.mp (hApp t)).2 r ht] with n hn
    exact (hb t n).1.trans_lt hn

private theorem choose_eq_descFactorial_real (x r : ℕ) :
    (x.choose r : ℝ) = (x.descFactorial r : ℝ) / (r ! : ℝ) := by
  apply (eq_div_iff (by positivity)).mpr
  have h : (x.descFactorial r : ℝ) = (r ! : ℝ) * (x.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x r
  rw [h, mul_comm]

/-- Nonnegative weighted mixed factorial limits imply pointwise product Poisson masses. -/
theorem tendsto_weighted_on_of_mixedFactorialLimits (E : ℕ → FiniteExperiment.{u})
    (X : ∀ n, (E n).Outcome → ι → ℕ) (w : ∀ n, (E n).Outcome → ℝ)
    (hw : ∀ n x, 0 ≤ w n x) (rate : ι → ℝ) (h : MixedFactorialLimits E X w rate) (a : ι → ℕ) :
    Tendsto (fun n => (E n).on (fun x => X n x = a) (w n)) atTop
      (𝓝 (∏ i, PoissonCells.poisson (rate i) (a i))) := by
  apply tendsto_weighted_on_of_binomial E X w hw rate ?_ a
  intro r
  simpa only [FiniteExperiment.mean, choose_eq_descFactorial_real, binomialLimit,
    Finset.prod_div_distrib, ← mul_div_assoc, Finset.sum_div] using
      (h r).div_const (∏ j, ((r j)! : ℝ))

end OpenProblems.QEDE060.FactorialCells
