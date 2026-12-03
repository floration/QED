import Solutions.QEDE060.OverlapSimplex

/-!
# Integer coordinates for the overlap cover

The stored columns are integer weights on the six permutation overlaps.
Each bisection doubles the common denominator and uses a sum at the new vertex.
-/

open Finset

namespace QEDE060

structure OverlapGrid where
  denominator : ℕ
  weights : Fin 5 → Fin 6 → ℕ

def OverlapGrid.numerator (g : OverlapGrid) (j : Fin 5) (p : ColourPair) : ℕ :=
  ∑ k, if permutationTable k p.1 = p.2 then g.weights j k else 0

def OverlapGrid.overlapDenominator (g : OverlapGrid) : ℕ := 3 * g.denominator

noncomputable def OverlapGrid.realize (g : OverlapGrid) : Cell ColourPair :=
  fun j p => (g.numerator j p : ℝ) / g.overlapDenominator

def OverlapGrid.bisect (g : OverlapGrid) (i j : Fin 5) : OverlapGrid :=
  ⟨2 * g.denominator, fun k r =>
    if k = i then g.weights i r + g.weights j r else 2 * g.weights k r⟩

theorem OverlapGrid.numerator_bisect (g : OverlapGrid) (i j k : Fin 5) (p : ColourPair) :
    (g.bisect i j).numerator k p =
      if k = i then g.numerator i p + g.numerator j p else 2 * g.numerator k p := by
  by_cases hk : k = i
  · subst k
    simp only [bisect, numerator, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by split <;> simp_all
  · simp only [bisect, numerator, if_neg hk, mul_sum]
    exact sum_congr rfl fun r _ => by split <;> simp_all

theorem OverlapGrid.realize_bisect (g : OverlapGrid) (hd : g.denominator ≠ 0) (i j : Fin 5) :
    (g.bisect i j).realize = bisectedCell g.realize i j := by
  have hD : (g.denominator : ℝ) ≠ 0 := by exact_mod_cast hd
  funext k p
  change ((g.bisect i j).numerator k p : ℝ) / (g.bisect i j).overlapDenominator = _
  rw [numerator_bisect]
  by_cases hk : k = i
  · subst k
    simp only [realize, if_true, overlapDenominator, bisect, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add, bisectedCell, Function.update_self, midpoint_eq_smul_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, invOf_eq_inv]
    field_simp [hD]
  · simp only [realize, if_neg hk, overlapDenominator, bisect, Nat.cast_mul,
      Nat.cast_ofNat, bisectedCell, Function.update_of_ne hk]
    field_simp [hD]

def initialOverlapGrid : OverlapGrid :=
  ⟨6, ![![0, 0, 0, 3, 3, 0], ![0, 0, 0, 0, 6, 0], ![0, 2, 2, 0, 0, 2],
    ![0, 0, 3, 0, 0, 3], ![0, 0, 0, 0, 0, 6]]⟩

private def rootNumerator (k : Fin 5) (p : ColourPair) : ℕ :=
  let a (r : Fin 6) : ℕ := if permutationTable r p.1 = p.2 then 1 else 0
  match k.val with
  | 0 => 3 * (a 3 + a 4)
  | 1 => 6 * a 4
  | 2 => 2 * (a 1 + a 2 + a 5)
  | 3 => 3 * (a 2 + a 5)
  | _ => 6 * a 5

private theorem initialNumerator : ∀ k p, initialOverlapGrid.numerator k p = rootNumerator k p := by
  decide

theorem initialOverlapGrid_realize : initialOverlapGrid.realize = sortedOverlapCell := by
  funext k p
  change (initialOverlapGrid.numerator k p : ℝ) / 18 = _
  rw [initialNumerator]
  fin_cases k <;> simp only [rootNumerator, sortedOverlapCell, permutationOverlap] <;>
    split_ifs <;> norm_num

/-- The two inequalities express the integer check on both sides of the uniform value. -/
def OverlapGrid.nearUniform (g : OverlapGrid) : Bool :=
  decide (∀ j p,
    10000000 * (9 * g.numerator j p) ≤ (10000000 + 9) * g.overlapDenominator ∧
    10000000 * g.overlapDenominator ≤
      10000000 * (9 * g.numerator j p) + 9 * g.overlapDenominator)

theorem OverlapGrid.vertex_near_uniform {g : OverlapGrid} (hd : 0 < g.denominator)
    (h : g.nearUniform = true) (j : Fin 5) (p : ColourPair) :
    |g.realize j p - (1 / 9 : ℝ)| ≤ 1 / 10000000 := by
  have hcheck := (of_decide_eq_true h) j p
  let d : ℝ := g.overlapDenominator
  let n : ℝ := g.numerator j p
  have hd' : 0 < d := by
    dsimp [d, overlapDenominator]
    positivity
  have hupper : (10000000 : ℝ) * (9 * n) ≤ (10000000 + 9) * d := by
    dsimp only [n, d]
    exact_mod_cast hcheck.1
  have hlower : (10000000 : ℝ) * d ≤ 10000000 * (9 * n) + 9 * d := by
    dsimp only [n, d]
    exact_mod_cast hcheck.2
  have h₁ : (1 / 9 - 1 / 10000000 : ℝ) ≤ n / d :=
    (le_div_iff₀ hd').2 (by linarith)
  have h₂ : n / d ≤ (1 / 9 + 1 / 10000000 : ℝ) :=
    (div_le_iff₀ hd').2 (by linarith)
  change |n / d - 1 / 9| ≤ 1 / 10000000
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem OverlapGrid.nearUniform_sound {g : OverlapGrid} (hd : 0 < g.denominator)
    (h : g.nearUniform = true) {x : Overlap} (hx : x ∈ cellHull g.realize) :
    ∀ p, |x p - (1 / 9 : ℝ)| ≤ 1 / 10000000 := by
  let box : Set Overlap := Set.univ.pi
    (fun _ => Set.Icc (1 / 9 - 1 / 10000000 : ℝ) (1 / 9 + 1 / 10000000))
  have hbox : Convex ℝ box := convex_pi fun _ _ => convex_Icc _ _
  have hvertices : Set.range g.realize ⊆ box := by
    rintro _ ⟨j, rfl⟩ p _
    obtain ⟨hl, hu⟩ := abs_le.1 (g.vertex_near_uniform hd h j p)
    exact ⟨by linarith, by linarith⟩
  intro p
  have hxp : x ∈ box := convexHull_min hvertices hbox hx
  obtain ⟨hl, hu⟩ := hxp p (Set.mem_univ _)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end QEDE060
