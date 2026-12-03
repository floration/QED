import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# The rainbow half-edge coefficient

At a vertex, a nonempty proper subset of the five half-edges can be
assigned to one of the two allowed neighbouring colours. The rest are
assigned to the other colour. The ordinary generating function records
the total assigned to the first colour in a colour class.
-/

namespace OpenProblems.QEDE060

open Polynomial

/-- The coefficient of the weight polynomial counts assignments of a given total weight. -/
theorem coeff_sum_pow_eq_ncard {ι R : Type*} [Fintype ι] [CommSemiring R]
    (weight : ι → ℕ) (vertices total : ℕ) :
    (((∑ x, (X : R[X]) ^ weight x) ^ vertices).coeff total : R) =
      ({f : Fin vertices → ι | ∑ v, weight (f v) = total}.ncard : R) := by
  classical
  rw [Fintype.sum_pow]
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hfilter : ({f : Fin vertices → ι | ∑ v, weight (f v) = total}).toFinset =
      Finset.univ.filter (fun f : Fin vertices → ι => ∑ v, weight (f v) = total) := by
    ext f
    simp
  rw [Set.ncard_eq_toFinset_card', hfilter, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∑ v, weight (f v) = total
  · simp [h]
  · have h' : total ≠ ∑ v, weight (f v) := Ne.symm h
    simp [h,h']

/-- Choices of the half-edges assigned to one colour in a locally rainbow vertex. -/
def rainbowChoices : Finset (Finset (Fin 5)) :=
  ((Finset.univ : Finset (Finset (Fin 5))).erase ∅).erase Finset.univ

@[simp]
theorem mem_rainbowChoices (a : Finset (Fin 5)) :
    a ∈ rainbowChoices ↔ a ≠ ∅ ∧ a ≠ Finset.univ := by
  simp [rainbowChoices,and_comm]

/-- The local polynomial of the rainbow choices. -/
noncomputable def rainbowVertexPolynomial : ℤ[X] :=
  ∑ a ∈ rainbowChoices, X ^ a.card

theorem rainbowVertexPolynomial_eq :
    rainbowVertexPolynomial = ((X : ℤ[X]) + 1)^5 - X^5 - 1 := by
  classical
  let f (a : Finset (Fin 5)) : ℤ[X] := X ^ a.card
  let all : Finset (Finset (Fin 5)) := Finset.univ
  have hsum : ∑ a ∈ all, f a = ((X : ℤ[X]) + 1)^5 := by
    simpa [f,all] using (Fintype.sum_pow_mul_eq_add_pow (Fin 5) (X : ℤ[X]) 1)
  have he₀ : (∑ a ∈ all.erase ∅, f a) + f ∅ = ∑ a ∈ all, f a :=
    Finset.sum_erase_add _ _ (by simp [all])
  have he₁ : (∑ a ∈ (all.erase ∅).erase Finset.univ, f a) + f Finset.univ =
      ∑ a ∈ all.erase ∅, f a :=
    Finset.sum_erase_add _ _ (by
      simp only [all, Finset.mem_erase, Finset.mem_univ, and_true]
      exact Finset.univ_nonempty.ne_empty)
  have hc : rainbowVertexPolynomial + X^5 + 1 = ((X : ℤ[X]) + 1)^5 := by
    calc
      _ = ((∑ a ∈ (all.erase ∅).erase Finset.univ, f a) + f Finset.univ) + f ∅ := by
        simp [rainbowVertexPolynomial,rainbowChoices,all,f]
      _ = (∑ a ∈ all.erase ∅, f a) + f ∅ := by rw [he₁]
      _ = _ := he₀.trans hsum
  rw [← hc]
  ring

/-- The coefficient for a colour class of size two times m in Díaz et al., Lemma 3.1. -/
theorem rainbow_class_coefficient (m : ℕ) :
    ((((X : ℤ[X]) + 1)^5 - X^5 - 1) ^ (2 * m)).coeff (5 * m) =
      ({f : Fin (2 * m) → ↥rainbowChoices |
        ∑ v, (f v).val.card = 5 * m}.ncard : ℤ) := by
  rw [← rainbowVertexPolynomial_eq]
  have hsum : rainbowVertexPolynomial = ∑ a : ↥rainbowChoices, (X : ℤ[X]) ^ a.val.card := by
    unfold rainbowVertexPolynomial
    rw [← Finset.sum_attach]
    rfl
  rw [hsum]
  exact coeff_sum_pow_eq_ncard (fun a : ↥rainbowChoices => a.val.card) _ _

end OpenProblems.QEDE060
