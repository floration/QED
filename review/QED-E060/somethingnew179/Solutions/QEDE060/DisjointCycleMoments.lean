import Solutions.QEDE060.CycleUnrooted

/-!
# Disjoint contributions to ordinary cycle moments

The cycle positions are labelled even when two of the lengths agree.
The disjoint part of a mixed falling-factorial moment counts these
ordered cycle choices with pairwise disjoint sets of vertices.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {ι : Type*} {n : ℕ}

abbrev RootedRealized (p : Pairing n) (k : ℕ) :=
  {l : CycleLabel n k // Realizes (finRotate k) p l}

def DisjointVertices {length : ι → ℕ} (a : ∀ j, CycleLabel n (length j)) : Prop :=
  Pairwise (fun i j => Disjoint (Set.range (a i).1) (Set.range (a j).1))

abbrev RootedFamily (p : Pairing n) (length : ι → ℕ) :=
  {a : ∀ j, RootedRealized p (length j) // DisjointVertices (fun j => (a j).val)}

abbrev CanonicalFamily (p : Pairing n) (length : ι → ℕ) (hLength : ∀ j, 0 < length j) :=
  {a : ∀ j, @CanonicalRealized n p (length j) ⟨(hLength j).ne'⟩ //
      DisjointVertices (fun j => (a j).val)}

private def component {length : ι → ℕ} (l : Label (Σ j, Fin (length j)) n) (j : ι) :
    CycleLabel n (length j) :=
  ((Function.Embedding.sigmaMk j).trans l.1, fun i => l.2 ⟨j,i⟩)

private def combine {length : ι → ℕ} (a : ∀ j, CycleLabel n (length j))
    (h : DisjointVertices a) : Label (Σ j, Fin (length j)) n :=
  (⟨fun x => (a x.1).1 x.2, by
      rintro ⟨i,u⟩ ⟨j,v⟩ he
      by_cases hij : i = j
      · subst j
        exact congrArg (Sigma.mk i) ((a i).1.injective he)
      · exact False.elim (Set.disjoint_left.mp (h hij) ⟨u,rfl⟩ ⟨v,he.symm⟩)⟩,
    fun x => (a x.1).2 x.2)

private theorem component_disjoint {length : ι → ℕ} (l : Label (Σ j, Fin (length j)) n) :
    DisjointVertices (component l) := by
  intro i j hij
  refine Set.disjoint_left.2 fun v hv hw => ?_
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  change l.1 ⟨i,a⟩ = v at ha
  change l.1 ⟨j,b⟩ = v at hb
  exact hij (congrArg Sigma.fst (l.1.injective (ha.trans hb.symm)))

private def rootFamilyEquiv (p : Pairing n) (length : ι → ℕ) :
    RootedFamily p length ≃
      {l : Label (Σ j, Fin (length j)) n // Realizes (familyRotation length) p l} where
  toFun a := ⟨combine (fun j => (a.val j).val) a.property,
    fun ⟨j,i⟩ => (a.val j).property i⟩
  invFun l := ⟨fun j => ⟨component l.val j, fun i => l.property ⟨j,i⟩⟩,
    component_disjoint l.val⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      rintro ⟨j,i⟩
      rfl
    · funext x
      cases x
      rfl

private abbrev Orientations (length : ι → ℕ) := ∀ j, Fin (length j) × Bool

private noncomputable def orientFamilyFunctions (p : Pairing n) (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    ((∀ j, @CanonicalRealized n p (length j) ⟨(hLength j).ne'⟩) × Orientations length) ≃
      (∀ j, RootedRealized p (length j)) where
  toFun a j := @orientEquiv n (length j) ⟨(hLength j).ne'⟩ p (a.1 j,a.2 j)
  invFun a :=
    (fun j => ((@orientEquiv n (length j) ⟨(hLength j).ne'⟩ p).symm (a j)).1,
      fun j => ((@orientEquiv n (length j) ⟨(hLength j).ne'⟩ p).symm (a j)).2)
  left_inv a := by
    rcases a with ⟨a,b⟩
    have h (j : ι) := (@orientEquiv n (length j) ⟨(hLength j).ne'⟩ p).symm_apply_apply (a j,b j)
    exact Prod.ext (funext fun j => congrArg Prod.fst (h j))
      (funext fun j => congrArg Prod.snd (h j))
  right_inv a := by
    funext j
    let : NeZero (length j) := ⟨(hLength j).ne'⟩
    exact (orientEquiv p).apply_symm_apply (a j)

private theorem orientFamilyFunctions_disjoint (p : Pairing n) (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j)
    (z : (∀ j, @CanonicalRealized n p (length j) ⟨(hLength j).ne'⟩) × Orientations length) :
    DisjointVertices (fun j => (z.1 j).val) ↔
      DisjointVertices (fun j => (orientFamilyFunctions p length hLength z j).val) := by
  have hr (j : ι) : Set.range (orientFamilyFunctions p length hLength z j).val.1 =
      Set.range (z.1 j).val.1 :=
    @orientEquiv_range n (length j) ⟨(hLength j).ne'⟩ p (z.1 j,z.2 j)
  unfold DisjointVertices
  simp only [hr]

/-- Independently choose a root and a direction for every member of a disjoint family. -/
noncomputable def orientFamilyEquiv (p : Pairing n) (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    (CanonicalFamily p length hLength × Orientations length) ≃ RootedFamily p length :=
  let regroup : (CanonicalFamily p length hLength × Orientations length) ≃
      {z : (∀ j, @CanonicalRealized n p (length j) ⟨(hLength j).ne'⟩) × Orientations length //
        DisjointVertices (fun j => (z.1 j).val)} :=
    ⟨fun z => ⟨(z.1.val,z.2),z.1.property⟩, fun z => ⟨⟨z.val.1,z.property⟩,z.val.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  regroup.trans ((orientFamilyFunctions p length hLength).subtypeEquiv
    (orientFamilyFunctions_disjoint p length hLength))

noncomputable def disjointCount (p : Pairing n) (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j) : ℕ := Nat.card (CanonicalFamily p length hLength)

theorem rootedCount_family_eq [Fintype ι] (p : Pairing n) (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j) :
    rootedCount (familyRotation length) p =
      (∏ j, 2 * length j) * disjointCount p length hLength := by
  have h := Nat.card_congr ((orientFamilyEquiv p length hLength).trans (rootFamilyEquiv p length))
  rw [Nat.card_prod, Nat.card_pi] at h
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.mul_comm _ 2] at h
  change disjointCount p length hLength * (∏ j, 2 * length j) =
    rootedCount (familyRotation length) p at h
  rw [← h, mul_comm]

noncomputable def meanDisjointCount [Fintype ι] (length : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (disjointCount p length hLength : ℝ)) / Fintype.card (Pairing n)

theorem meanDisjointCount_eq_rooted [Fintype ι] (length : ι → ℕ) (hLength : ∀ j, 0 < length j)
    (n : ℕ) :
    meanDisjointCount length hLength n =
      meanRootedCount (familyRotation length) n / ((∏ j, 2 * length j : ℕ) : ℝ) := by
  have hnorm : 0 < ∏ j, 2 * length j := Finset.prod_pos (fun j _ => Nat.mul_pos (by decide) (hLength j))
  apply (eq_div_iff (by exact_mod_cast hnorm.ne')).2
  unfold meanDisjointCount meanRootedCount
  simp_rw [rootedCount_family_eq _ _ hLength, Nat.cast_mul, ← Finset.mul_sum]
  ring

/-- Exact ordinary mixed factorial contribution from vertex-disjoint cycles. -/
theorem meanDisjointCount_even [Fintype ι] (length : ι → ℕ) (hLength : ∀ j, 0 < length j)
    (m : ℕ) (h : (∑ j, length j) ≤ 5*m) :
    meanDisjointCount length hLength (2*m) =
      ((2*m : ℕ).descFactorial (∑ j, length j) : ℝ) * 20^(∑ j, length j) /
        (∏ i ∈ Finset.range (∑ j, length j), (2 * ((5*m - (∑ j, length j) : ℕ) + i) + 1 : ℝ)) /
        ((∏ j, 2 * length j : ℕ) : ℝ) := by
  rw [meanDisjointCount_eq_rooted, meanRootedCount_family_even length m h]

open Filter Topology

/-- The disjoint contribution tends to a product of the Poisson means. -/
theorem tendsto_meanDisjointCount_even [Fintype ι] (length : ι → ℕ) (hLength : ∀ j, 0 < length j) :
    Tendsto (fun m : ℕ => meanDisjointCount length hLength (2*m)) atTop
      (𝓝 (∏ j, 4 ^ length j / (2 * length j : ℝ))) := by
  have h := (tendsto_meanRootedCount_family_even length).div_const ((∏ j, 2 * length j : ℕ) : ℝ)
  simp_rw [meanDisjointCount_eq_rooted]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat] using h

end OpenProblems.QEDE060.CycleWitness
