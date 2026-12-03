import Solutions.QEDE060.OverlapSymmetry
import Solutions.QEDE060.TangentGrid
import Solutions.QEDE060.VertexCertificate

/-!
# Integer checker for the overlap cover

A terminal cell is inside the local neighbourhood, or it carries a tangent
grid whose envelope is strictly below the uniform value at all vertices.
-/

namespace QEDE060

inductive OverlapLeaf where
  | nearUniform
  | strict (tangent : TangentGrid)

def OverlapGrid.checkLeaf (g : OverlapGrid) : OverlapLeaf → Bool
  | .nearUniform => g.nearUniform
  | .strict tangent => tangent.edgeCheck && g.strictVertices tangent.coefficients

def checkOverlapCover : CoverTree OverlapLeaf → OverlapGrid → Bool
  | .leaf w, g => g.checkLeaf w
  | .split i j l r, g =>
    decide (i ≠ j) && (checkOverlapCover l (g.bisect i j) && checkOverlapCover r (g.bisect j i))

noncomputable def uniformOverlap : Overlap := fun _ => 1 / 9

/-- Each point in a checked cover is local or has a strictly bounding envelope. -/
theorem checkOverlapCover_classify
    {tree : CoverTree OverlapLeaf} {g : OverlapGrid} (hd : 0 < g.denominator)
    (h : checkOverlapCover tree g = true) :
    ∀ x ∈ cellHull g.realize,
      (∀ p, |x p - (1 / 9 : ℝ)| ≤ 1 / 10000000) ∨
        ∃ t : TangentGrid, t.edgeCheck = true ∧ overlapEnvelope t.realCoefficients x < uniformLogValue := by
  induction tree generalizing g with
  | leaf w =>
    intro x hx
    cases w with
    | nearUniform =>
      exact Or.inl (g.nearUniform_sound hd h hx)
    | strict t =>
      have hcheck : t.edgeCheck = true ∧ g.strictVertices t.coefficients = true :=
        Bool.and_eq_true_iff.mp h
      exact Or.inr ⟨t, hcheck.1, g.strictVertices_sound hd hcheck.2 x hx⟩
  | split i j l r ihl ihr =>
    have hcheck : decide (i ≠ j) = true ∧
        (checkOverlapCover l (g.bisect i j) && checkOverlapCover r (g.bisect j i)) = true :=
      Bool.and_eq_true_iff.mp h
    have hij := of_decide_eq_true hcheck.1
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hcheck.2
    intro x hx
    rw [cellHull_bisect _ hij, ← g.realize_bisect hd.ne' i j, ← g.realize_bisect hd.ne' j i] at hx
    exact hx.elim (ihl (Nat.mul_pos (by decide) hd) hl x) (ihr (Nat.mul_pos (by decide) hd) hr x)

/-- Soundness of the entire cover from the local bound and the factor envelopes. -/
theorem checkOverlapCover_sound {f : Overlap → ℝ}
    (htangent : ∀ t : TangentGrid, t.edgeCheck = true → ∀ x, IsOverlap x →
      f x ≤ overlapEnvelope t.realCoefficients x)
    (hnear : ∀ x, IsOverlap x → x ≠ uniformOverlap →
      (∀ p, |x p - (1 / 9 : ℝ)| ≤ 1 / 10000000) → f x < uniformLogValue)
    {tree : CoverTree OverlapLeaf} {g : OverlapGrid} (hd : 0 < g.denominator)
    (h : checkOverlapCover tree g = true) :
    ∀ x ∈ cellHull g.realize, IsOverlap x → x ≠ uniformOverlap → f x < uniformLogValue := by
  intro x hx ho hne
  rcases checkOverlapCover_classify hd h x hx with hlocal | ⟨t, ht, hbound⟩
  · exact hnear x ho hne hlocal
  · exact (htangent t ht x ho).trans_lt hbound

/-- The finite cover suffices for every normalized overlap by colour symmetry. -/
theorem checkInitialOverlapCover_sound {f : Overlap → ℝ}
    (htangent : ∀ t : TangentGrid, t.edgeCheck = true → ∀ x, IsOverlap x →
      f x ≤ overlapEnvelope t.realCoefficients x)
    (hnear : ∀ x, IsOverlap x → x ≠ uniformOverlap →
      (∀ p, |x p - (1 / 9 : ℝ)| ≤ 1 / 10000000) → f x < uniformLogValue)
    (hsymm : ∀ (a : ColourAction) (x : Overlap), f (x ∘ a.apply) = f x)
    {tree : CoverTree OverlapLeaf} (h : checkOverlapCover tree initialOverlapGrid = true)
    {x : Overlap} (hx : IsOverlap x) (hne : x ≠ uniformOverlap) : f x < uniformLogValue := by
  obtain ⟨a, y, hy, rfl⟩ := isOverlap_has_sorted_representative hx
  rw [← initialOverlapGrid_realize] at hy
  rw [hsymm a y]
  apply checkOverlapCover_sound htangent hnear (by decide) h y hy
  · exact a.isOverlap_of_comp hx
  · intro he
    subst y
    exact hne rfl

end QEDE060
