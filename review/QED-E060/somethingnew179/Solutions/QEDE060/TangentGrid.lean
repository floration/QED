import Solutions.QEDE060.ConcavityCertificate
import Solutions.QEDE060.FixedPointLog
import Solutions.QEDE060.OverlapSimplex

/-!
# Integer tangent-plane witnesses

At each colour pair the four reference coordinates follow the lexicographic
order of its neighbours. The witness stores these positive integers and the
scaled integer dual potential at each colour pair.
-/

namespace QEDE060

open Finset

/-- Row-major index of a colour pair. -/
def tangentColourIndex (p : ColourPair) : ℕ := 3 * p.1.val + p.2.val

def tangentAdjacent (p q : ColourPair) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

instance (p q : ColourPair) : Decidable (tangentAdjacent p q) :=
  inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ p.2 ≠ q.2))

private def otherColour (p : Fin 3) (side : Fin 2) : Fin 3 :=
  if side.val < p.val then ⟨side.val, by omega⟩ else ⟨side.val + 1, by omega⟩

private def colourSlot (p q : Fin 3) : Fin 2 :=
  if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩

/-- The four neighbours in the order used for a two-by-two spectrum. -/
def tangentNeighbour (p : ColourPair) (i : Fin 4) : ColourPair :=
  (otherColour p.1 ⟨i.val / 2, by omega⟩, otherColour p.2 ⟨i.val % 2, by omega⟩)

/-- The reference coordinate associated with an adjacent colour pair. -/
def tangentSlot (p q : ColourPair) : Fin 4 :=
  ⟨2 * (colourSlot p.1 q.1).val + (colourSlot p.2 q.2).val, by omega⟩

theorem tangentNeighbour_adjacent :
    ∀ p i, tangentAdjacent p (tangentNeighbour p i) := by decide

theorem tangentNeighbour_slot :
    ∀ p q, tangentAdjacent p q → tangentNeighbour p (tangentSlot p q) = q := by decide

theorem tangentSlot_neighbour :
    ∀ p i, tangentSlot p (tangentNeighbour p i) = i := by decide

theorem tangentNeighbour_ordered :
    ∀ p i j, i < j →
      tangentColourIndex (tangentNeighbour p i) < tangentColourIndex (tangentNeighbour p j) := by
  decide

theorem tangentNeighbour_injective (p : ColourPair) : Function.Injective (tangentNeighbour p) :=
  fun i j h => by
    simpa only [tangentSlot_neighbour] using congrArg (tangentSlot p) h

private theorem tangentColourIndex_injective : Function.Injective tangentColourIndex := by decide

structure TangentGrid where
  x : ColourPair → Fin 4 → ℕ
  W : ColourPair → ℤ

namespace TangentGrid

private def positive (g : TangentGrid) : Prop :=
  (∀ p i, 0 < g.x p i) ∧ (∀ p, 0 < partitionNat (g.x p)) ∧
    ∀ p i, 0 < firstMomentNat (g.x p) i

private instance (g : TangentGrid) : Decidable g.positive := by
  unfold positive
  infer_instance

/-- An upper bound for the scaled value of `log N - 2 log x` on an oriented edge. -/
def slopeUpper (g : TangentGrid) (p q : ColourPair) : ℤ :=
  let slot := tangentSlot p q
  ((fixedPointLog (firstMomentNat (g.x p) slot)).2 : ℤ) -
    2 * ((fixedPointLog (g.x p slot)).1 : ℤ)

private def edgeTests (g : TangentGrid) : Prop :=
  ∀ p q, tangentAdjacent p q → tangentColourIndex p < tangentColourIndex q →
    g.slopeUpper p q + g.slopeUpper q p ≤ g.W p + g.W q

private instance (g : TangentGrid) : Decidable g.edgeTests := by
  unfold edgeTests
  infer_instance

/-- Test positivity and the 18 unordered edge inequalities using integers. -/
def edgeCheck (g : TangentGrid) : Bool :=
  decide g.positive && decide g.edgeTests

/-- Integer envelope coefficients, with common denominator `2 * certificateLogScale`. -/
def coefficients (g : TangentGrid) (p : ColourPair) : ℤ :=
  5 * g.W p - 3 * ((fixedPointLog (partitionNat (g.x p))).1 : ℤ)

noncomputable def realCoefficients (g : TangentGrid) : Overlap :=
  fun p => (g.coefficients p : ℝ) / (2 * certificateLogScale)

noncomputable def logPartition (g : TangentGrid) (p : ColourPair) : ℝ :=
  Real.log (partitionNat (g.x p))

private noncomputable def rawSlope (g : TangentGrid) (p : ColourPair) (i : Fin 4) : ℝ :=
  Real.log (firstMomentNat (g.x p) i) - 2 * Real.log (g.x p i)

/-- The exact derivative in the four-neighbour coordinates. -/
noncomputable def factorSlope (g : TangentGrid) (p : ColourPair) (i : Fin 4) : ℝ :=
  (g.rawSlope p i - g.logPartition p) / 2

/-- The same factor slope indexed by its neighbouring vertex. -/
noncomputable def slope (g : TangentGrid) (p q : ColourPair) : ℝ :=
  g.factorSlope p (tangentSlot p q)

noncomputable def potential (g : TangentGrid) (p : ColourPair) : ℝ :=
  ((g.W p : ℝ) / certificateLogScale - g.logPartition p) / 2

private theorem scale_pos : 0 < (certificateLogScale : ℝ) :=
  by norm_num [certificateLogScale]

private theorem edgeCheck_positive {g : TangentGrid} (h : g.edgeCheck = true) :
    g.positive := by
  unfold edgeCheck at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem reference_pos {g : TangentGrid} (h : g.edgeCheck = true) (p : ColourPair) (i : Fin 4) :
    0 < g.x p i := (edgeCheck_positive h).1 p i

theorem logPartition_eq (g : TangentGrid) (p : ColourPair) :
    g.logPartition p = Real.log (partition (fun i => (g.x p i : ℝ))) := by
  rw [logPartition, partitionNat_cast]

theorem factorSlope_eq {g : TangentGrid} (h : g.edgeCheck = true) (p : ColourPair) (i : Fin 4) :
    g.factorSlope p i =
      (1 / 2 : ℝ) * Real.log (firstMoment (fun j => (g.x p j : ℝ)) i /
        partition (fun j => (g.x p j : ℝ))) - Real.log (g.x p i) := by
  have hp : (partitionNat (g.x p) : ℝ) ≠ 0 := by
    exact_mod_cast ((edgeCheck_positive h).2.1 p).ne'
  have hm : (firstMomentNat (g.x p) i : ℝ) ≠ 0 := by
    exact_mod_cast ((edgeCheck_positive h).2.2 p i).ne'
  rw [← firstMomentNat_cast, ← partitionNat_cast, Real.log_div hm hp]
  unfold factorSlope rawSlope logPartition
  ring

private theorem slopeUpper_sound (g : TangentGrid) (h : g.positive) (p q : ColourPair) :
    (certificateLogScale : ℝ) * g.rawSlope p (tangentSlot p q) ≤ (g.slopeUpper p q : ℝ) := by
  let i := tangentSlot p q
  have hx := (fixedPointLog_sound (g.x p i) (h.1 p i)).1
  have hm := (fixedPointLog_sound (firstMomentNat (g.x p) i) (h.2.2 p i)).2
  simp only [slopeUpper, rawSlope, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  change (certificateLogScale : ℝ) *
    (Real.log (firstMomentNat (g.x p) i) - 2 * Real.log (g.x p i)) ≤
      ((fixedPointLog (firstMomentNat (g.x p) i)).2 : ℝ) -
        2 * ((fixedPointLog (g.x p i)).1 : ℝ)
  linarith only [hx, hm]

private theorem edgeCheck_integer {g : TangentGrid} (h : g.edgeCheck = true)
    {p q : ColourPair} (he : tangentAdjacent p q) :
    g.slopeUpper p q + g.slopeUpper q p ≤ g.W p + g.W q := by
  have hd : g.edgeTests := by
    unfold edgeCheck at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rcases lt_or_gt_of_ne (show tangentColourIndex p ≠ tangentColourIndex q from
      fun hindex => he.1 (congrArg Prod.fst (tangentColourIndex_injective hindex))) with hpq | hqp
  · exact hd p q he hpq
  · simpa only [add_comm] using hd q p ⟨Ne.symm he.1, Ne.symm he.2⟩ hqp

theorem edgeCheck_sound {g : TangentGrid} (h : g.edgeCheck = true)
    {p q : ColourPair} (he : tangentAdjacent p q) :
    g.slope p q + g.slope q p ≤ g.potential p + g.potential q := by
  have hs₁ := g.slopeUpper_sound (edgeCheck_positive h) p q
  have hs₂ := g.slopeUpper_sound (edgeCheck_positive h) q p
  have he' : (g.slopeUpper p q : ℝ) + (g.slopeUpper q p : ℝ) ≤
      (g.W p : ℝ) + (g.W q : ℝ) := by exact_mod_cast edgeCheck_integer h he
  have hdiv : g.rawSlope p (tangentSlot p q) + g.rawSlope q (tangentSlot q p) ≤
      ((g.W p : ℝ) + (g.W q : ℝ)) / certificateLogScale := by
    apply (le_div_iff₀ scale_pos).2
    rw [add_mul, mul_comm _ (certificateLogScale : ℝ), mul_comm _ (certificateLogScale : ℝ)]
    exact (add_le_add hs₁ hs₂).trans he'
  rw [add_div] at hdiv
  unfold slope factorSlope potential
  linarith only [hdiv]

theorem coefficients_sound {g : TangentGrid} (h : g.edgeCheck = true) (p : ColourPair) :
    g.logPartition p + 5 * g.potential p ≤ g.realCoefficients p := by
  have hlog := (fixedPointLog_sound (partitionNat (g.x p)) ((edgeCheck_positive h).2.1 p)).1
  have hd : (certificateLogScale : ℝ) ≠ 0 := scale_pos.ne'
  calc
    _ = (5 * (g.W p : ℝ) - 3 * certificateLogScale * g.logPartition p) /
        (2 * certificateLogScale) := by
      unfold potential
      field_simp [hd]
      ring
    _ ≤ _ := by
      unfold realCoefficients coefficients logPartition
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hlog]

theorem sum_neighbour_slopes (g : TangentGrid) (p : ColourPair) (m : Overlap)
    (hm : ∀ q, 0 ≤ m q) (hallowed : ∀ q, 0 < m q → tangentAdjacent p q) :
    (∑ q : ColourPair, m q * g.slope p q) =
      ∑ i : Fin 4, m (tangentNeighbour p i) * g.factorSlope p i := by
  have hImage : (univ.image (tangentNeighbour p)) = univ.filter (tangentAdjacent p) := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact tangentNeighbour_adjacent p i
    · intro he
      exact ⟨tangentSlot p q, tangentNeighbour_slot p q he⟩
  calc
    _ = ∑ q ∈ univ.filter (tangentAdjacent p), m q * g.slope p q := by
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases he : tangentAdjacent p q
      · simp only [if_pos he]
      · have hz : m q = 0 := le_antisymm (le_of_not_gt fun hq => he (hallowed q hq)) (hm q)
        simp only [if_neg he, hz, zero_mul]
    _ = _ := by
      rw [← hImage, sum_image (tangentNeighbour_injective p).injOn]
      apply sum_congr rfl
      intro i _
      rw [slope, tangentSlot_neighbour]

/-- Every checked tangent grid is a valid envelope wherever the individual factor tangents apply. -/
theorem envelope_of_edgeCheck (g : TangentGrid) (hg : g.edgeCheck = true)
    (m : ColourPair → ColourPair → ℝ) (n factor : Overlap)
    (hn : ∀ p, 0 ≤ n p) (hm : ∀ p q, 0 ≤ m p q)
    (hsymm : ∀ p q, m p q = m q p) (hmass : ∀ p, ∑ q, m p q = 5 * n p)
    (hallowed : ∀ p q, 0 < m p q → tangentAdjacent p q)
    (hfactor : ∀ p, factor p ≤ n p * g.logPartition p +
      (∑ i : Fin 4, m p (tangentNeighbour p i) * g.factorSlope p i) +
      (3 / 2 : ℝ) * (n p * Real.log (n p))) :
    (∑ p, factor p) ≤ overlapEnvelope g.realCoefficients n := by
  have hedge := sum_edge_tangents_le m g.slope n g.potential hm hsymm hmass
    (fun p q h => edgeCheck_sound hg (hallowed p q h))
  calc
    _ ≤ ∑ p, (n p * g.logPartition p + (∑ q, m p q * g.slope p q) +
        (3 / 2 : ℝ) * (n p * Real.log (n p))) := by
      apply sum_le_sum
      intro p _
      rw [g.sum_neighbour_slopes p (m p) (hm p) (hallowed p)]
      exact hfactor p
    _ = (∑ p, n p * g.logPartition p) + (∑ p, ∑ q, m p q * g.slope p q) +
        ∑ p, (3 / 2 : ℝ) * (n p * Real.log (n p)) := by
      simp only [sum_add_distrib]
    _ ≤ (∑ p, n p * g.logPartition p) + 5 * (∑ p, n p * g.potential p) +
        ∑ p, (3 / 2 : ℝ) * (n p * Real.log (n p)) :=
      add_le_add (add_le_add le_rfl hedge) le_rfl
    _ = overlapEnvelope (fun p => g.logPartition p + 5 * g.potential p) n := by
      unfold overlapEnvelope
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      exact add_le_add (mul_le_mul_of_nonneg_left (g.coefficients_sound hg p) (hn p)) le_rfl

end TangentGrid

end QEDE060
