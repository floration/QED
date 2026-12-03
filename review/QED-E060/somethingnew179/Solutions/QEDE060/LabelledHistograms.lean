import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/-!
# Labellings of a finite set with specified histogram

An assignment with histogram `size` and a labelling within each fibre give
one bijection with the canonical disjoint union of the fibres.
-/

open Finset
open scoped Nat

namespace QEDE060

namespace LabelledHistograms

variable {α κ : Type*}

abbrev Fibre (f : α → κ) (k : κ) := {x : α // f x = k}

abbrev Assignments (α : Type*) (size : κ → ℕ) :=
  {f : α → κ // ∀ k, Nat.card (Fibre f k) = size k}

private abbrev Labels (size : κ → ℕ) := Σ k : κ, Fin (size k)

private def canonicalFibre {size : κ → ℕ} (k : κ) :
    Fibre (Sigma.fst : Labels size → κ) k ≃ Fin (size k) where
  toFun := fun ⟨⟨j, i⟩, h⟩ => h ▸ i
  invFun := fun i => ⟨⟨k, i⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, i⟩, h⟩; cases h; rfl
  right_inv _ := rfl

private def labelFibre {size : κ → ℕ} (e : α ≃ Labels size) (k : κ) :
    Fibre (fun x => (e x).1) k ≃ Fin (size k) :=
  (e.subtypeEquiv fun _ => Iff.rfl).trans (canonicalFibre k)

private def assignmentOfLabels {size : κ → ℕ} (e : α ≃ Labels size) : Assignments α size :=
  ⟨fun x => (e x).1, fun k => (Nat.card_congr (labelFibre e k)).trans (Nat.card_fin _)⟩

private def combine {size : κ → ℕ} (f : α → κ) (e : ∀ k, Fibre f k ≃ Fin (size k)) :
    α ≃ Labels size :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)

private theorem combine_fibre {size : κ → ℕ} (f : α → κ) (e : ∀ k, Fibre f k ≃ Fin (size k))
    {k : κ} (x : Fibre f k) : combine f e x.val = ⟨k, e k x⟩ := by
  rcases x with ⟨x, h⟩
  cases h
  rfl

private noncomputable def labelsEquiv (size : κ → ℕ) :
    (Σ f : Assignments α size, ∀ k, Fibre f.val k ≃ Fin (size k)) ≃ (α ≃ Labels size) :=
  Equiv.ofBijective (fun z => combine z.1.val z.2) (by
    constructor
    · rintro ⟨f, e⟩ ⟨f', e'⟩ h
      have hf : f = f' := Subtype.ext (funext fun x => congrArg (fun l : α ≃ Labels size => (l x).1) h)
      subst f'
      have he : e = e' := by
        funext k
        apply Equiv.ext
        intro x
        have hx := congrArg (fun l : α ≃ Labels size => l x.val) h
        change combine f.val e x.val = combine f.val e' x.val at hx
        rw [combine_fibre, combine_fibre] at hx
        exact eq_of_heq (Sigma.mk.inj_iff.mp hx).2
      subst e'
      rfl
    · intro l
      refine ⟨⟨assignmentOfLabels l, labelFibre l⟩, ?_⟩
      apply Equiv.ext
      intro x
      rfl)

variable [Fintype α] [Fintype κ]

private noncomputable def chooseLabels {size : κ → ℕ} (f : Assignments α size) (k : κ) :
    Fibre f.val k ≃ Fin (size k) := by
  classical
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, f.property, Fintype.card_fin]

theorem card_mul_factorials (size : κ → ℕ) (htotal : ∑ k, size k = Fintype.card α) :
    Nat.card (Assignments α size) * (∏ k, (size k)!) = (Fintype.card α)! := by
  classical
  have hcard (f : Assignments α size) :
      Fintype.card (∀ k, Fibre f.val k ≃ Fin (size k)) = ∏ k, (size k)! := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro k _
    rw [Fintype.card_equiv (chooseLabels f k), ← Nat.card_eq_fintype_card, f.property]
  have hlabels : Fintype.card (Labels size) = Fintype.card α := by
    simpa [Fintype.card_sigma] using htotal
  have heq : Fintype.card (α ≃ Labels size) = (Fintype.card α)! := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hlabels.symm)]
  rw [Nat.card_eq_fintype_card, ← heq, ← Fintype.card_congr (labelsEquiv size), Fintype.card_sigma]
  simp only [hcard, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

theorem card_eq_multinomial (size : κ → ℕ) (htotal : ∑ k, size k = Fintype.card α) :
    Nat.card (Assignments α size) = Nat.multinomial univ size := by
  unfold Nat.multinomial
  rw [htotal]
  exact (Nat.div_eq_of_eq_mul_left (prod_pos fun k _ => Nat.factorial_pos (size k))
    (card_mul_factorials size htotal).symm).symm

abbrev Histogram (κ : Type*) [Fintype κ] (size : ℕ) :=
  {h : κ → Fin (size + 1) // ∑ k, (h k).val = size}

noncomputable def fibreSize (f : α → κ) (k : κ) : ℕ := Nat.card (Fibre f k)

theorem fibreSize_sum (f : α → κ) : ∑ k, fibreSize f k = Fintype.card α := by
  classical
  simpa only [Fintype.card_sigma, fibreSize, Nat.card_eq_fintype_card] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv f)

noncomputable def histogramOf (f : α → κ) : Histogram κ (Fintype.card α) := by
  classical
  refine ⟨fun k => ⟨fibreSize f k, ?_⟩, fibreSize_sum f⟩
  exact Nat.lt_succ_of_le (by
    rw [fibreSize, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _)

private theorem histogramOf_eq {f : α → κ} {h : Histogram κ (Fintype.card α)} :
    histogramOf f = h ↔ ∀ k, fibreSize f k = (h.val k).val := by
  constructor
  · intro ht k
    exact congrArg (fun x : Histogram κ (Fintype.card α) => (x.val k).val) ht
  · intro ht
    exact Subtype.ext (funext fun k => Fin.ext (ht k))

theorem card_histogramFibre (h : Histogram κ (Fintype.card α)) :
    Nat.card {f : α → κ // histogramOf f = h} = Nat.multinomial univ (fun k => (h.val k).val) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => histogramOf_eq)]
  exact card_eq_multinomial _ h.property

theorem sum_histograms [DecidableEq α] [DecidableEq κ] (φ : Histogram κ (Fintype.card α) → ℕ) :
    (∑ f : α → κ, φ (histogramOf f)) =
      ∑ h, Nat.multinomial univ (fun k => (h.val k).val) * φ h := by
  classical
  calc
    _ = ∑ x : Σ h : Histogram κ (Fintype.card α), {f : α → κ // histogramOf f = h},
        φ (histogramOf x.2.val) :=
      ((Equiv.sigmaFiberEquiv histogramOf).sum_comp (fun f : α → κ => φ (histogramOf f))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro h _
      have hh (f : {f : α → κ // histogramOf f = h}) : φ (histogramOf f.val) = φ h :=
        congrArg φ f.property
      simp only [hh, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card,
        card_histogramFibre]

theorem sum_comp_fibreSize (f : α → κ) (w : κ → ℕ) :
    (∑ a, w (f a)) = ∑ k, fibreSize f k * w k := by
  classical
  calc
    _ = ∑ x : Σ k : κ, Fibre f k, w (f x.2.val) :=
      ((Equiv.sigmaFiberEquiv f).sum_comp (w ∘ f)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro k _
      have h (x : Fibre f k) : w (f x.val) = w k := congrArg w x.property
      simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, fibreSize, Nat.card_eq_fintype_card]

theorem prod_comp_fibreSize (f : α → κ) (w : κ → ℕ) :
    (∏ a, w (f a)) = ∏ k, w k ^ fibreSize f k := by
  classical
  calc
    _ = ∏ x : Σ k : κ, Fibre f k, w (f x.2.val) :=
      ((Equiv.sigmaFiberEquiv f).prod_comp (w ∘ f)).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro k _
      have h (x : Fibre f k) : w (f x.val) = w k := congrArg w x.property
      simp only [h, prod_const, card_univ, fibreSize, Nat.card_eq_fintype_card]

theorem comp_fibreSize {ι : Type*} [DecidableEq ι] (f : α → κ) (g : κ → ι) (j : ι) :
    fibreSize (g ∘ f) j = ∑ k, if g k = j then fibreSize f k else 0 := by
  classical
  rw [fibreSize, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  change (∑ a, if g (f a) = j then (1 : ℕ) else 0) = _
  rw [sum_comp_fibreSize f (fun k => if g k = j then 1 else 0)]
  exact sum_congr rfl fun k _ => by by_cases h : g k = j <;> simp [h]

end LabelledHistograms

end QEDE060
