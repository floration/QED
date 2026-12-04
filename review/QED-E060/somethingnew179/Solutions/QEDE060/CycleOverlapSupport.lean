import Solutions.QEDE060.MixedCycleCounts
import Solutions.QEDE060.CycleOverlap

/-!
# Density of the support of intersecting cycle choices

Each occupied vertex contributes at least two used slots. Since lengths
are grouped by distinct indices, an intersecting choice contains distinct
cycles, so its support has a vertex with at least three used slots.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : Pairing n}
variable {length multiplicity : ι → ℕ} {hLength : ∀ j, 0 < length j}

abbrev MarkedPositions (length multiplicity : ι → ℕ) :=
  Σ j, Fin (multiplicity j) × Fin (length j)

def markedStub (a : MarkedChoices p length multiplicity hLength)
    (x : MarkedPositions length multiplicity × Bool) : Fin n × Fin 5 :=
  stub (a x.1.1 x.1.2.1).val x.1.2.2 x.2

/-- Distinct occupied half-edges of a family. -/
def markedSupport (a : MarkedChoices p length multiplicity hLength) : Finset (Fin n × Fin 5) :=
  Finset.univ.image (markedStub a)

theorem markedSupport_uses (a : MarkedChoices p length multiplicity hLength)
    (j : ι) (m : Fin (multiplicity j)) : UsesSlots (a j m).val (markedSupport a) := by
  intro i b
  let z : MarkedPositions length multiplicity × Bool := (⟨j,m,i⟩,b)
  change markedStub a z ∈ markedSupport a
  exact Finset.mem_image_of_mem (markedStub a) (Finset.mem_univ z)

theorem partner_mem_markedSupport (a : MarkedChoices p length multiplicity hLength)
    {x : Fin n × Fin 5} (hx : x ∈ markedSupport a) : p.partner x ∈ markedSupport a := by
  obtain ⟨⟨⟨j,m,i⟩,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  let c := (a j m).val
  have hc : Realizes (finRotate (length j)) p c := (a j m).property.1
  cases b
  · change p.partner (stub c i false) ∈ markedSupport a
    rw [hc i]
    exact markedSupport_uses a j m (finRotate (length j) i) true
  · let i' := (finRotate (length j)).symm i
    have h : p.partner (stub c i' false) = stub c i true := by
      simpa only [Equiv.apply_symm_apply,i'] using hc i'
    change p.partner (stub c i true) ∈ markedSupport a
    rw [← h, p.involutive]
    exact markedSupport_uses a j m i' false

theorem markedDisjoint_of_twoSlots (a : MarkedChoices p length multiplicity hLength)
    (hl : Function.Injective length) (hS : AtMostTwoSlots (↑(markedSupport a) : Set (Fin n × Fin 5))) :
    MarkedDisjoint a := by
  rintro ⟨j,m⟩ ⟨j',m'⟩ hne
  refine Set.disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨i,hi⟩ := hx
  obtain ⟨i',hi'⟩ := hy
  let : NeZero (length j) := ⟨(hLength j).ne'⟩
  let : NeZero (length j') := ⟨(hLength j').ne'⟩
  have h := eq_of_intersecting_twoSlots hS (a j m) (a j' m')
    (markedSupport_uses a j m) (markedSupport_uses a j' m') i i' (hi.trans hi'.symm)
  have he : j = j' := hl h.1
  subst j'
  exact hne (congrArg (Sigma.mk j) ((a j).injective (eq_of_heq h.2)))

private theorem occupied_degree_ge_two (a : MarkedChoices p length multiplicity hLength)
    {u : Fin n} (hu : u ∈ (markedSupport a).image Prod.fst) :
    2 ≤ ((markedSupport a).filter (fun x => x.1 = u)).card := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨⟨j,m,i⟩,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  let c := (a j m).val
  have hne : stub c i false ≠ stub c i true :=
    fun h => Bool.false_ne_true ((c.2 i).injective (congrArg Prod.snd h))
  have hsub : ({stub c i false,stub c i true} : Finset _) ⊆
      (markedSupport a).filter (fun x => x.1 = (markedStub a (⟨j,m,i⟩,b)).1) := by
    intro x hx
    rcases (Finset.mem_insert.mp hx) with rfl | hx
    · exact Finset.mem_filter.mpr ⟨markedSupport_uses a j m i false,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨markedSupport_uses a j m i true,rfl⟩
  rw [← Finset.card_pair hne]
  exact Finset.card_le_card hsub

private theorem occupied_degree_ge_three_of_branching (a : MarkedChoices p length multiplicity hLength)
    (hS : ¬AtMostTwoSlots (↑(markedSupport a) : Set (Fin n × Fin 5))) :
    ∃ u ∈ (markedSupport a).image Prod.fst, 3 ≤ ((markedSupport a).filter (fun x => x.1 = u)).card := by
  by_contra hn
  apply hS
  intro u i j k hij hi hj hk
  by_cases hki : k = i
  · exact Or.inl hki
  by_cases hkj : k = j
  · exact Or.inr hkj
  exfalso
  have hsub : ({(u,i),(u,j),(u,k)} : Finset _) ⊆
      (markedSupport a).filter (fun x => x.1 = u) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hi,rfl⟩
    · exact Finset.mem_filter.mpr ⟨hj,rfl⟩
    · exact Finset.mem_filter.mpr ⟨hk,rfl⟩
  have hcard : ({(u,i),(u,j),(u,k)} : Finset _).card = 3 := by
    have hik : i ≠ k := fun h => hki h.symm
    have hjk : j ≠ k := fun h => hkj h.symm
    simp [Finset.card_insert_of_notMem, hij,hik,hjk]
  apply hn
  exact ⟨u,Finset.mem_image_of_mem Prod.fst hi,hcard ▸ Finset.card_le_card hsub⟩

/-- Distinct intersecting cycles use more than twice as many slots as occupied vertices. -/
theorem markedSupport_card_gt_twice_vertices (a : MarkedChoices p length multiplicity hLength)
    (hl : Function.Injective length) (hIntersects : ¬MarkedDisjoint a) :
    2 * ((markedSupport a).image Prod.fst).card < (markedSupport a).card := by
  obtain ⟨u,hu,hdegree⟩ :=
    occupied_degree_ge_three_of_branching a (fun h => hIntersects (markedDisjoint_of_twoSlots a hl h))
  rw [Finset.card_eq_sum_card_image Prod.fst, mul_comm 2,
    show ((markedSupport a).image Prod.fst).card * 2 =
      ∑ _u ∈ (markedSupport a).image Prod.fst, (2 : ℕ) by simp]
  exact Finset.sum_lt_sum (fun _ hw => occupied_degree_ge_two a hw)
    ⟨u,hu,lt_of_lt_of_le (by decide) hdegree⟩

end OpenProblems.QEDE060.CycleWitness
