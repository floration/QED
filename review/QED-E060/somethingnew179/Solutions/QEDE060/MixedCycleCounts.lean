import Solutions.QEDE060.DisjointCycleMoments

/-!
# Disjoint and intersecting parts of a mixed falling-factorial count

For each length, an injection chooses the prescribed number of distinct
cycles, in order. The disjoint families from the preceding count form
exactly the subfamily with pairwise disjoint occupied vertices.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {ι : Type*} {n : ℕ}

abbrev MarkedChoices (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :=
  ∀ j, Fin (multiplicity j) ↪ @CanonicalRealized n p (length j) ⟨(hLength j).ne'⟩

def MarkedDisjoint {p : Pairing n} {length multiplicity : ι → ℕ} {hLength : ∀ j, 0 < length j}
    (a : MarkedChoices p length multiplicity hLength) : Prop :=
  DisjointVertices (fun z : Σ j, Fin (multiplicity j) => (a z.1 z.2).val)

private def markedEquiv (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    CanonicalFamily p (fun z : Σ j, Fin (multiplicity j) => length z.1) (fun z => hLength z.1) ≃
      {a : MarkedChoices p length multiplicity hLength // MarkedDisjoint a} where
  toFun a := ⟨fun j => ⟨fun i => a.val ⟨j,i⟩, by
    intro i k he
    by_contra hn
    have hne : (⟨j,i⟩ : Σ j, Fin (multiplicity j)) ≠ ⟨j,k⟩ :=
      fun h => hn ((Function.Embedding.sigmaMk (β := fun j => Fin (multiplicity j)) j).injective h)
    have hd := Set.disjoint_left.mp (a.property hne)
    let zero : Fin (length j) := ⟨0,hLength j⟩
    have hv : (a.val ⟨j,i⟩).val.1 zero ∈ Set.range (a.val ⟨j,i⟩).val.1 := ⟨zero,rfl⟩
    exact hd hv ⟨zero, (congrArg (fun c => c.val.1 zero) he).symm⟩⟩, a.property⟩
  invFun a := ⟨fun z => a.val z.1 z.2, a.property⟩
  left_inv a := by
    apply Subtype.ext
    funext z
    cases z
    rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    apply Function.Embedding.ext
    intro i
    rfl

/-- All marked choices, including intersecting ones, give the mixed falling factorial. -/
theorem card_markedChoices [Fintype ι] (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    Nat.card (MarkedChoices p length multiplicity hLength) =
      ∏ j, (@cycleCount n p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j) := by
  classical
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  rfl

noncomputable def intersectingMarkedCount (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) : ℕ :=
  Nat.card {a : MarkedChoices p length multiplicity hLength // ¬ MarkedDisjoint a}

/-- The exact difference between the mixed count and its disjoint contribution. -/
theorem mixed_count_split [Fintype ι] (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    (∏ j, (@cycleCount n p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j)) =
      disjointCount p (fun z : Σ j, Fin (multiplicity j) => length z.1) (fun z => hLength z.1) +
        intersectingMarkedCount p length multiplicity hLength := by
  classical
  rw [← card_markedChoices p length multiplicity hLength, disjointCount,
    intersectingMarkedCount, Nat.card_congr (markedEquiv p length multiplicity hLength), ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl MarkedDisjoint).symm

noncomputable def mixedMean [Fintype ι] (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (n : ℕ) : ℝ :=
  (∑ p : Pairing n, ((∏ j,
      (@cycleCount n p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j) : ℕ) : ℝ)) /
    Fintype.card (Pairing n)

noncomputable def intersectingMean (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (intersectingMarkedCount p length multiplicity hLength : ℝ)) /
    Fintype.card (Pairing n)

theorem mixedMean_eq [Fintype ι] (length multiplicity : ι → ℕ) (hLength : ∀ j, 0 < length j)
    (n : ℕ) :
    mixedMean length multiplicity hLength n =
      meanDisjointCount (fun z : Σ j, Fin (multiplicity j) => length z.1) (fun z => hLength z.1) n +
        intersectingMean length multiplicity hLength n := by
  unfold mixedMean meanDisjointCount intersectingMean
  have h (p : Pairing n) :
      ((∏ j, (@cycleCount n p (length j) ⟨(hLength j).ne'⟩).descFactorial (multiplicity j) : ℕ) : ℝ) =
        (disjointCount p (fun z : Σ j, Fin (multiplicity j) => length z.1) (fun z => hLength z.1) : ℝ) +
          (intersectingMarkedCount p length multiplicity hLength : ℝ) := by
    rw [mixed_count_split p length multiplicity hLength, Nat.cast_add]
  simp only [h, Finset.sum_add_distrib, add_div]

open Filter Topology

/-- A vanishing intersecting mean is sufficient for the full ordinary factorial limit. -/
theorem tendsto_mixedMean_of_intersecting [Fintype ι] (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j)
    (hIntersecting : Tendsto (fun m : ℕ => intersectingMean length multiplicity hLength (2*m))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => mixedMean length multiplicity hLength (2*m)) atTop
      (𝓝 (∏ j, (4 ^ length j / (2 * length j : ℝ)) ^ multiplicity j)) := by
  have h := (tendsto_meanDisjointCount_even (fun z : Σ j, Fin (multiplicity j) => length z.1)
    (fun z => hLength z.1)).add hIntersecting
  simp_rw [mixedMean_eq]
  simpa only [add_zero, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using h

end OpenProblems.QEDE060.CycleWitness
