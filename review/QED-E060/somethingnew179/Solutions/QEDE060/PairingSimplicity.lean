import Solutions.QEDE060.Pairings

/-!
# Simplicity and the first two cycle counts

In a configuration the absence of 1-cycles (loops) and 2-cycles (pairs
of parallel edges) is exactly the event used to obtain a simple graph.
Each defect is oriented by the order of its labels, so it is counted once.
-/

namespace OpenProblems.QEDE060

namespace Pairing

variable {n : ℕ}

/-- The vertex of the partner of a labelled half-edge. -/
def mateVertex (p : Pairing n) (u : Fin n) (i : Fin 5) : Fin n :=
  (p.partner (u,i)).1

/-- Each loop is represented by its lesser half-edge. -/
def loopEvents (p : Pairing n) : Set (Fin n × Fin 5) :=
  {a | p.mateVertex a.1 a.2 = a.1 ∧ a.2 < (p.partner a).2}

/-- Each pair of parallel nonloop edges is represented at its lesser vertex. -/
def doubleEvents (p : Pairing n) : Set (Fin n × Fin 5 × Fin 5) :=
  {a | a.2.1 < a.2.2 ∧ a.1 < p.mateVertex a.1 a.2.1 ∧
    p.mateVertex a.1 a.2.1 = p.mateVertex a.1 a.2.2}

private theorem mateVertex_back (p : Pairing n) (u : Fin n) (i : Fin 5) :
    p.mateVertex (p.partner (u,i)).1 (p.partner (u,i)).2 = u :=
  congrArg Prod.fst (p.involutive (u,i))

/-- A pairing realises a simple graph exactly when its vertex incidences have no defects. -/
theorem mem_simplePairings_iff_incidence (p : Pairing n) :
    p ∈ simplePairings n ↔
      (∀ u i, p.mateVertex u i ≠ u) ∧ (∀ u, Function.Injective (p.mateVertex u)) := by
  constructor
  · rintro ⟨G, _, hG⟩
    have hg := (p.simpleGraph_eq_some_iff G).mp hG
    refine ⟨?_, ?_⟩
    · intro u i h
      have ha : G.Adj u (p.mateVertex u i) := hg.adjacent u i
      rw [h] at ha
      exact G.irrefl ha
    · intro u i j h
      exact (hg.bijective u).injective (Subtype.ext h)
  · rintro ⟨hloop, hinj⟩
    let G : SimpleGraph (Fin n) := {
      Adj := fun u v => ∃ i, p.mateVertex u i = v
      symm := by
        constructor
        intro u v
        rintro ⟨i, hi⟩
        subst v
        exact ⟨(p.partner (u,i)).2, p.mateVertex_back u i⟩
      loopless := by
        constructor
        intro u
        rintro ⟨i, hi⟩
        exact hloop u i hi }
    have hG : p.Realizes G := {
      adjacent := fun u i => ⟨i,rfl⟩
      bijective := fun u => ⟨
        fun i j h => hinj u (congrArg Subtype.val h),
        fun v => by
          obtain ⟨i, hi⟩ := v.property
          exact ⟨i, Subtype.ext hi⟩⟩ }
    refine ⟨G, ?_, (p.simpleGraph_eq_some_iff G).mpr hG⟩
    intro u
    let e := Equiv.ofBijective _ (hG.bijective u)
    exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr e.symm).trans (Nat.card_fin 5))

/-- The oriented loop encoding detects all loop incidences. -/
theorem loopEvents_eq_empty_iff (p : Pairing n) :
    p.loopEvents = ∅ ↔ ∀ u i, p.mateVertex u i ≠ u := by
  rw [← Set.not_nonempty_iff_eq_empty]
  constructor
  · intro hn u i hi
    let j := (p.partner (u,i)).2
    have hj : p.partner (u,i) = (u,j) := Prod.ext hi rfl
    have hij : i ≠ j := by
      intro h
      exact p.no_fixed (u,i) (hj.trans (congrArg (Prod.mk u) h.symm))
    rcases lt_or_gt_of_ne hij with h | h
    · exact hn ⟨(u,i), hi, h⟩
    · have hback : p.partner (u,j) = (u,i) := by
        rw [← hj, p.involutive]
      have hloop' : p.mateVertex u j = u := congrArg Prod.fst hback
      have hi' : j < (p.partner (u,j)).2 := by simpa only [hback] using h
      exact hn ⟨(u,j), hloop', hi'⟩
  · rintro hl ⟨⟨u,i⟩, hi, _⟩
    exact hl u i hi

private theorem doubleEvents_nonempty_of_lt (p : Pairing n) {u v : Fin n} {i j : Fin 5}
    (huv : u < v) (hij : i ≠ j)
    (hi : p.mateVertex u i = v) (hj : p.mateVertex u j = v) : p.doubleEvents.Nonempty := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨(u,i,j), h, hi ▸ huv, hi.trans hj.symm⟩
  · exact ⟨(u,j,i), h, hj ▸ huv, hj.trans hi.symm⟩

/-- With loops absent, the double-edge encoding detects every repeated neighbour. -/
theorem doubleEvents_eq_empty_iff (p : Pairing n) (hloop : ∀ u i, p.mateVertex u i ≠ u) :
    p.doubleEvents = ∅ ↔ ∀ u, Function.Injective (p.mateVertex u) := by
  rw [← Set.not_nonempty_iff_eq_empty]
  constructor
  · intro hd u i j hv
    by_contra hij
    let v := p.mateVertex u i
    have huv : u ≠ v := (hloop u i).symm
    rcases lt_or_gt_of_ne huv with h | h
    · exact hd (p.doubleEvents_nonempty_of_lt h hij rfl hv.symm)
    · let k := (p.partner (u,i)).2
      let l := (p.partner (u,j)).2
      have hk : p.partner (v,k) = (u,i) := p.involutive (u,i)
      have hl : p.partner (v,l) = (u,j) := by
        have hprod : (v,l) = p.partner (u,j) := Prod.ext hv rfl
        rw [hprod, p.involutive]
      have hkl : k ≠ l := by
        intro hkl
        apply hij
        exact congrArg Prod.snd (hk.symm.trans (hkl ▸ hl))
      exact hd (p.doubleEvents_nonempty_of_lt h hkl
        (congrArg Prod.fst hk) (congrArg Prod.fst hl))
  · rintro hinj ⟨⟨u,i,j⟩, hi, _, hv⟩
    exact hi.ne (hinj u hv)

/-- The simple-graph event is the joint zero event for loops and double edges. -/
theorem mem_simplePairings_iff_no_short_cycles (p : Pairing n) :
    p ∈ simplePairings n ↔ p.loopEvents.ncard = 0 ∧ p.doubleEvents.ncard = 0 := by
  rw [mem_simplePairings_iff_incidence, Set.ncard_eq_zero, Set.ncard_eq_zero,
    loopEvents_eq_empty_iff]
  exact and_congr_right (fun h => (p.doubleEvents_eq_empty_iff h).symm)

end Pairing

end OpenProblems.QEDE060
