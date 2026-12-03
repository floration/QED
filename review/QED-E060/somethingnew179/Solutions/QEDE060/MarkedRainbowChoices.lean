import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Solutions.QEDE060.RainbowCoefficient

/-!
# Slot choices with prescribed neighbour colours

A set of forced clockwise slots must be included, and a set of forced
counterclockwise slots must be omitted. The remaining choices have an
ordinary generating polynomial, with the two monochromatic assignments
removed when available.
-/

namespace OpenProblems.QEDE060.Rainbow

open Polynomial

/-- Rainbow assignments with two disjoint sets of forced slots. -/
def forcedChoices (A B : Finset (Fin 5)) : Finset (Finset (Fin 5)) :=
  rainbowChoices.filter (fun S => A ⊆ S ∧ Disjoint S B)

/-- Exponent counts all clockwise slots, including the forced ones. -/
noncomputable def forcedPolynomial (A B : Finset (Fin 5)) : ℤ[X] :=
  ∑ S ∈ forcedChoices A B, X ^ S.card

@[simp] theorem forcedChoices_empty : forcedChoices ∅ ∅ = rainbowChoices := by simp [forcedChoices]

@[simp] theorem forcedPolynomial_empty : forcedPolynomial ∅ ∅ = rainbowVertexPolynomial := by
  simp [forcedPolynomial,rainbowVertexPolynomial]

private def allChoices (A B : Finset (Fin 5)) : Finset (Finset (Fin 5)) :=
  Finset.univ.filter (fun S => A ⊆ S ∧ Disjoint S B)

private def freeSlots (A B : Finset (Fin 5)) : Finset (Fin 5) := Finset.univ \ (A ∪ B)

private theorem allChoices_sum (A B : Finset (Fin 5)) (h : Disjoint A B) :
    (∑ S ∈ allChoices A B, (X : ℤ[X]) ^ S.card) =
      X ^ A.card * ∑ T ∈ (freeSlots A B).powerset, X ^ T.card := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun S _ => S \ A)
  · intro S hS
    have hs := (Finset.mem_filter.mp hS).2
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨hxS,hxA⟩ := Finset.mem_sdiff.mp hx
    have hxB : x ∉ B := fun hxB => Finset.disjoint_left.mp hs.2 hxS hxB
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => (Finset.mem_union.mp hu).elim hxA hxB⟩
  · intro S hS T hT he
    calc
      S = (S \ A) ∪ A := (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS).2.1).symm
      _ = T := by rw [he,Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT).2.1]
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    have hT (x : Fin 5) (hx : x ∈ T) : x ∉ A ∪ B := (Finset.mem_sdiff.mp (hsub hx)).2
    have hTA : Disjoint T A :=
      Finset.disjoint_left.mpr fun x hx hxA => hT x hx (Finset.mem_union_left _ hxA)
    have hTB : Disjoint (T ∪ A) B := by
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hT x hx (Finset.mem_union_right _ hxB)
      · exact Finset.disjoint_left.mp h hx hxB
    exact ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_right,hTB⟩,
      Finset.union_sdiff_cancel_right hTA⟩
  · intro S hS
    have hA := (Finset.mem_filter.mp hS).2.1
    rw [Finset.card_sdiff_of_subset hA, ← pow_add, Nat.add_sub_of_le (Finset.card_le_card hA)]

private theorem free_sum (F : Finset (Fin 5)) :
    (∑ T ∈ F.powerset, (X : ℤ[X]) ^ T.card) = (X+1)^F.card := by
  rw [Finset.sum_powerset_apply_card (fun i => (X : ℤ[X]) ^ i), add_pow]
  simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]

private theorem marked_erase (A B : Finset (Fin 5)) :
    forcedChoices A B = ((allChoices A B).erase ∅).erase Finset.univ := by
  ext S
  simp [forcedChoices, allChoices, and_assoc, and_left_comm, and_comm]

private theorem sum_erase {α R : Type*} [DecidableEq α] [AddCommGroup R]
    (s : Finset α) (a : α) (f : α → R) :
    (∑ x ∈ s.erase a, f x) = (∑ x ∈ s, f x) - if a ∈ s then f a else 0 := by
  by_cases h : a ∈ s
  · rw [if_pos h, eq_sub_iff_add_eq]
    exact Finset.sum_erase_add _ _ h
  · simp [h]

/-- The marked polynomial is a binomial factor with up to two extreme terms removed. -/
theorem forcedPolynomial_eq (A B : Finset (Fin 5)) (h : Disjoint A B) :
    forcedPolynomial A B = X^A.card * (X+1)^(5-(A.card+B.card)) -
      (if A = ∅ then 1 else 0) - (if B = ∅ then X^5 else 0) := by
  have he : (∅ : Finset (Fin 5)) ∈ allChoices A B ↔ A = ∅ := by simp [allChoices]
  have hud : Disjoint (Finset.univ : Finset (Fin 5)) B ↔ B = ∅ := by
    constructor
    · intro hd
      exact Finset.eq_empty_of_forall_notMem fun x hx =>
        Finset.disjoint_left.mp hd (Finset.mem_univ x) hx
    · rintro rfl
      simp
  have hf : (Finset.univ : Finset (Fin 5)) ∈ (allChoices A B).erase ∅ ↔ B = ∅ := by
    simp [allChoices,Finset.univ_nonempty.ne_empty,hud]
  have hfree : (freeSlots A B).card = 5-(A.card+B.card) := by
    rw [freeSlots,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint h,Finset.card_univ,Fintype.card_fin]
  unfold forcedPolynomial
  rw [marked_erase,sum_erase,sum_erase]
  simp only [he,hf,Finset.card_empty,pow_zero,Finset.card_univ,Fintype.card_fin]
  rw [allChoices_sum A B h,free_sum,hfree]

/-- The marked coefficients use the local factor evaluated at one. -/
theorem forcedPolynomial_eval_one (A B : Finset (Fin 5)) (h : Disjoint A B) :
    (forcedPolynomial A B).eval 1 =
      (2 : ℤ)^(5-(A.card+B.card)) - (if A=∅ then 1 else 0) - (if B=∅ then 1 else 0) := by
  rw [forcedPolynomial_eq A B h]
  by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hA,hB,show (1+1 : ℤ)=2 by decide]

/-- A vertex with one prescribed neighbour colour has fifteen slot choices. -/
theorem forcedPolynomial_one_slot (i : Fin 5) :
    (forcedPolynomial {i} ∅).eval 1 = 15 ∧ (forcedPolynomial ∅ {i}).eval 1 = 15 := by
  constructor
  · rw [forcedPolynomial_eval_one _ _ (by simp)]
    norm_num
  · rw [forcedPolynomial_eval_one _ _ (by simp)]
    norm_num

/-- Two slots prescribed to different colours give eight remaining choices. -/
theorem forcedPolynomial_two_different (i j : Fin 5) (h : i ≠ j) :
    (forcedPolynomial {i} {j}).eval 1 = 8 := by
  rw [forcedPolynomial_eval_one _ _ (by simpa using h)]
  norm_num

/-- Two slots prescribed to the same colour give seven remaining choices. -/
theorem forcedPolynomial_two_same (i j : Fin 5) (h : i ≠ j) :
    (forcedPolynomial {i,j} ∅).eval 1 = 7 ∧ (forcedPolynomial ∅ {i,j}).eval 1 = 7 := by
  constructor
  · rw [forcedPolynomial_eval_one _ _ (by simp)]
    simp [Finset.card_pair h]
  · rw [forcedPolynomial_eval_one _ _ (by simp)]
    simp [Finset.card_pair h]

/-- Coefficients of products count assignments even when the allowed choices differ by vertex. -/
theorem coeff_prod_eq_ncard {ι R : Type*} [Fintype ι] [CommSemiring R] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℕ) (total : ℕ) :
    ((∏ i, ∑ x : κ i, (X : R[X]) ^ w i x).coeff total : R) =
      ({f : ∀ i, κ i | ∑ i, w i (f i) = total}.ncard : R) := by
  classical
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hfilter : ({f : ∀ i, κ i | ∑ i, w i (f i) = total}).toFinset =
      Finset.univ.filter (fun f : ∀ i, κ i => ∑ i, w i (f i) = total) := by
    ext f
    simp
  rw [Set.ncard_eq_toFinset_card', hfilter, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : (∑ i, w i (f i)) = total
  · simp [h]
  · simp [h,Ne.symm h]

theorem coeff_forcedPolynomial_prod {ι : Type*} [Fintype ι]
    (A B : ι → Finset (Fin 5)) (total : ℕ) :
    (∏ i, forcedPolynomial (A i) (B i)).coeff total =
      ({f : ∀ i, ↥(forcedChoices (A i) (B i)) |
        ∑ i, (f i).val.card = total}.ncard : ℤ) := by
  have h (i : ι) : forcedPolynomial (A i) (B i) =
      ∑ S : ↥(forcedChoices (A i) (B i)), (X : ℤ[X]) ^ S.val.card := by
    unfold forcedPolynomial
    rw [← Finset.sum_attach]
    rfl
  simp_rw [h]
  exact coeff_prod_eq_ncard (fun i (x : ↥(forcedChoices (A i) (B i))) => x.val.card) total

end OpenProblems.QEDE060.Rainbow
