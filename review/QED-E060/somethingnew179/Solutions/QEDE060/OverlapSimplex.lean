import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Solutions.QEDE060.Subdivision

/-!
# Overlap domain of the maximum hypothesis

The six permutations are in lexicographic order, as in the integer cover
certificate. Their even indices are 0, 3 and 4.
-/

open Finset

namespace QEDE060

abbrev ColourPair := Fin 3 × Fin 3
abbrev Overlap := ColourPair → ℝ

def IsOverlap (n : Overlap) : Prop :=
  (∀ p, 0 ≤ n p) ∧ (∀ i, ∑ j : Fin 3, n (i, j) = 1 / 3) ∧
    (∀ j, ∑ i : Fin 3, n (i, j) = 1 / 3)

def permutationTable (k : Fin 6) (i : Fin 3) : Fin 3 :=
  match k.val, i.val with
  | 0, 0 | 1, 0 | 2, 1 | 3, 2 | 4, 1 | 5, 2 => 0
  | 0, 1 | 1, 2 | 2, 0 | 3, 0 | 4, 2 | 5, 1 => 1
  | _, _ => 2

private theorem table_bijective : ∀ k, Function.Bijective (permutationTable k) := by decide

private theorem table_injective : Function.Injective permutationTable := by decide

noncomputable def colourPermutation (k : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (permutationTable k) (table_bijective k)

noncomputable def permutationEnumeration : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective colourPermutation <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h => table_injective (congrArg Equiv.toFun h), by norm_num [Fintype.card_perm, Nat.factorial]⟩

noncomputable def permutationOverlap (k : Fin 6) (p : ColourPair) : ℝ :=
  if permutationTable k p.1 = p.2 then 1 / 3 else 0

noncomputable def overlapMixture (w : Fin 6 → ℝ) (p : ColourPair) : ℝ :=
  ∑ k, w k * permutationOverlap k p

/-- Birkhoff's theorem gives the six weights used by the cover certificate. -/
theorem isOverlap_has_weights {n : Overlap} (hn : IsOverlap n) :
    ∃ w : Fin 6 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ overlapMixture w = n := by
  let m : Matrix (Fin 3) (Fin 3) ℝ := fun i j => 3 * n (i, j)
  have hm : m ∈ doublyStochastic ℝ (Fin 3) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨fun i j => mul_nonneg (by norm_num) (hn.1 _), ?_, ?_⟩
    · intro i
      simp [m, ← mul_sum, hn.2.1 i]
    · intro j
      simp [m, ← mul_sum, hn.2.2 j]
  obtain ⟨w, hw, htotal, hmatrix⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  refine ⟨fun k => w (permutationEnumeration k), fun k => hw _, ?_, ?_⟩
  · rw [permutationEnumeration.sum_comp w, htotal]
  · funext p
    have h := congrFun (congrFun hmatrix p.1) p.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [← permutationEnumeration.sum_comp (fun σ => w σ * σ.permMatrix ℝ p.1 p.2)] at h
    have hvertex (k : Fin 6) : (permutationEnumeration k).permMatrix ℝ p.1 p.2 =
        3 * permutationOverlap k p := by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        permutationEnumeration, colourPermutation, Equiv.ofBijective_apply, permutationOverlap,
        Option.mem_def, Option.some.injEq]
      split_ifs <;> norm_num
    simp_rw [hvertex, show ∀ k : Fin 6,
      w (permutationEnumeration k) * (3 * permutationOverlap k p) =
      3 * (w (permutationEnumeration k) * permutationOverlap k p) by intro k; ring, ← mul_sum] at h
    change 3 * overlapMixture (fun k => w (permutationEnumeration k)) p = 3 * n p at h
    linarith

noncomputable def shiftedWeights (w : Fin 6 → ℝ) (d : ℝ) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 | 3 | 4 => w k - d
  | _ => w k + d

private def parityShift (k : Fin 6) : ℤ :=
  match k.val with
  | 0 | 3 | 4 => -1
  | _ => 1

private theorem parityIncidence : ∀ p : ColourPair,
    (∑ k : Fin 6, if permutationTable k p.1 = p.2 then parityShift k else 0) = 0 := by decide

private theorem shiftedWeights_eq_add (w : Fin 6 → ℝ) (d : ℝ) (k : Fin 6) :
    shiftedWeights w d k = w k + d * (parityShift k : ℝ) := by
  fin_cases k <;> norm_num [shiftedWeights, parityShift] <;> ring

theorem overlapMixture_shifted (w : Fin 6 → ℝ) (d : ℝ) :
    overlapMixture (shiftedWeights w d) = overlapMixture w := by
  funext p
  have hsum : (∑ k : Fin 6, if permutationTable k p.1 = p.2 then (parityShift k : ℝ) else 0) = 0 := by
    exact_mod_cast parityIncidence p
  have hzero : (∑ k : Fin 6, (parityShift k : ℝ) * permutationOverlap k p) = 0 := by
    calc
      _ = (∑ k : Fin 6, if permutationTable k p.1 = p.2 then (parityShift k : ℝ) else 0) * (1 / 3) := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        unfold permutationOverlap
        split <;> simp_all
      _ = 0 := by rw [hsum, zero_mul]
  simp only [overlapMixture, shiftedWeights_eq_add, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum, hzero, mul_zero, add_zero]

/-- The unique affine redundancy lets an even weight be zero. -/
theorem isOverlap_has_reduced_weights {n : Overlap} (hn : IsOverlap n) :
    ∃ w : Fin 6 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ overlapMixture w = n ∧
      (w 0 = 0 ∨ w 3 = 0 ∨ w 4 = 0) := by
  obtain ⟨w, hw, htotal, hm⟩ := isOverlap_has_weights hn
  let d := min (w 0) (min (w 3) (w 4))
  have hd : 0 ≤ d := le_min (hw _) (le_min (hw _) (hw _))
  have hd₀ : d ≤ w 0 := min_le_left _ _
  have hd₃ : d ≤ w 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₄ : d ≤ w 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨shiftedWeights w d, ?_, ?_, (overlapMixture_shifted _ _).trans hm, ?_⟩
  · intro k
    fin_cases k
    · exact sub_nonneg.mpr hd₀
    · exact add_nonneg (hw 1) hd
    · exact add_nonneg (hw 2) hd
    · exact sub_nonneg.mpr hd₃
    · exact sub_nonneg.mpr hd₄
    · exact add_nonneg (hw 5) hd
  · simp only [Fin.sum_univ_six] at htotal ⊢
    change (w 0 - d) + (w 1 + d) + (w 2 + d) + (w 3 - d) + (w 4 - d) + (w 5 + d) = 1
    linarith only [htotal]
  · rcases min_choice (w 0) (min (w 3) (w 4)) with h | h
    · left; simp [shiftedWeights, show d = w 0 from h]
    · rcases min_choice (w 3) (w 4) with h' | h'
      · right; left; simp [shiftedWeights, show d = w 3 from h.trans h']
      · right; right; simp [shiftedWeights, show d = w 4 from h.trans h']

noncomputable def sortedOverlapCell (k : Fin 5) (p : ColourPair) : ℝ :=
  match k.val with
  | 0 => (permutationOverlap 3 p + permutationOverlap 4 p) / 2
  | 1 => permutationOverlap 4 p
  | 2 => (permutationOverlap 1 p + permutationOverlap 2 p + permutationOverlap 5 p) / 3
  | 3 => (permutationOverlap 2 p + permutationOverlap 5 p) / 2
  | _ => permutationOverlap 5 p

/-- Sorted weights with the first even weight zero lie in the initial five-vertex cell. -/
theorem sorted_weights_mem_cell (w : Fin 6 → ℝ) (h₀ : w 0 = 0) (ha : 0 ≤ w 3)
    (hab : w 3 ≤ w 4) (hc : 0 ≤ w 1) (hcd : w 1 ≤ w 2) (hde : w 2 ≤ w 5)
    (htotal : ∑ k, w k = 1) : overlapMixture w ∈ cellHull sortedOverlapCell := by
  let u (k : Fin 5) : ℝ := match k.val with
    | 0 => 2 * w 3
    | 1 => w 4 - w 3
    | 2 => 3 * w 1
    | 3 => 2 * (w 2 - w 1)
    | _ => w 5 - w 2
  refine mem_convexHull_of_exists_fintype u sortedOverlapCell ?_ ?_ (fun k => ⟨k, rfl⟩) ?_
  · intro k
    fin_cases k
    · exact mul_nonneg (by norm_num) ha
    · exact sub_nonneg.mpr hab
    · exact mul_nonneg (by norm_num) hc
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hcd)
    · exact sub_nonneg.mpr hde
  · simp only [Fin.sum_univ_six] at htotal
    simp only [Fin.sum_univ_five]
    change 2 * w 3 + (w 4 - w 3) + 3 * w 1 + 2 * (w 2 - w 1) + (w 5 - w 2) = 1
    linarith only [htotal, h₀]
  · funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_five, Fin.sum_univ_six, overlapMixture]
    norm_num [u, sortedOverlapCell]
    rw [h₀]
    ring

end QEDE060
