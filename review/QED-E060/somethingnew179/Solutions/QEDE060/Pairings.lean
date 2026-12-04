import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Pi
import Solutions.QEDE060.PairingTransfer

/-!
# Pairings of five half-edges at each labelled vertex

A simple graph is realised by a pairing when the half-edges at every
vertex go bijectively to its neighbours. Labelling each vertex's
neighbours gives exactly all pairings above that simple graph.
-/

namespace OpenProblems.QEDE060

/-- A pairing is a fixed-point-free involution on labelled half-edges. -/
structure Pairing (n : ℕ) where
  partner : Fin n × Fin 5 → Fin n × Fin 5
  involutive : Function.Involutive partner
  no_fixed : ∀ a, partner a ≠ a

namespace Pairing

variable {n : ℕ}

private theorem ext_partner {p q : Pairing n} (h : p.partner = q.partner) : p = q := by
  cases p
  cases q
  cases h
  rfl

noncomputable instance : Fintype (Pairing n) :=
  Fintype.ofInjective partner (fun _ _ h => ext_partner h)

/-- Each incident half-edge corresponds to a distinct neighbour in the graph. -/
structure Realizes (p : Pairing n) (G : SimpleGraph (Fin n)) : Prop where
  adjacent : ∀ u i, G.Adj u (p.partner (u, i)).1
  bijective : ∀ u, Function.Bijective
    (fun i => (⟨(p.partner (u, i)).1, adjacent u i⟩ : G.neighborSet u))

private theorem realizes_adj_iff {p : Pairing n} {G : SimpleGraph (Fin n)}
    (h : p.Realizes G) (u v : Fin n) : G.Adj u v ↔ ∃ i, (p.partner (u, i)).1 = v := by
  constructor
  · intro huv
    obtain ⟨i, hi⟩ := (h.bijective u).2 ⟨v, huv⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi⟩
    simpa only [hi] using h.adjacent u i

private theorem realizes_unique {p : Pairing n} {G H : SimpleGraph (Fin n)}
    (hG : p.Realizes G) (hH : p.Realizes H) : G = H := by
  ext u v
  rw [realizes_adj_iff hG, realizes_adj_iff hH]

/-- The simple graph of a pairing, if all its incidences realise a simple graph. -/
noncomputable def simpleGraph (p : Pairing n) : Option (SimpleGraph (Fin n)) :=
  open Classical in
  if h : ∃ G, p.Realizes G then some (Classical.choose h) else none

theorem simpleGraph_eq_some_iff (p : Pairing n) (G : SimpleGraph (Fin n)) :
    p.simpleGraph = some G ↔ p.Realizes G := by
  classical
  unfold simpleGraph
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun heq => heq ▸ Classical.choose_spec h,
      fun hG => realizes_unique (Classical.choose_spec h) hG⟩
  · rename_i h
    refine ⟨?_, fun hG => (h ⟨G, hG⟩).elim⟩
    intro heq
    cases heq

private abbrev NeighbourLabels (G : SimpleGraph (Fin n)) :=
  ∀ u, Fin 5 ≃ G.neighborSet u

private def fromLabels {G : SimpleGraph (Fin n)} (e : NeighbourLabels G) : Pairing n where
  partner a := (e a.1 a.2, (e (e a.1 a.2)).symm ⟨a.1, G.adj_symm (e a.1 a.2).property⟩)
  involutive := by
    rintro ⟨u, i⟩
    let v : Fin n := (e u i).val
    let a : G.neighborSet v := ⟨u, G.adj_symm (e u i).property⟩
    let j := (e v).symm a
    have hu : (e v j).val = u := congrArg Subtype.val ((e v).apply_symm_apply a)
    change ((e v j).val, (e (e v j).val).symm _) = (u, i)
    refine Prod.ext hu ?_
    have back (w : Fin n) (hw : w = u) (h : G.Adj w v) : (e w).symm ⟨v, h⟩ = i := by
      subst w
      exact (e u).symm_apply_apply i
    exact back _ hu _
  no_fixed := by
    rintro ⟨u, i⟩ heq
    have h := (e u i).property
    have huv : (e u i).val = u := congrArg Prod.fst heq
    exact G.irrefl (huv ▸ h)

private theorem fromLabels_realizes {G : SimpleGraph (Fin n)} (e : NeighbourLabels G) :
    (fromLabels e).Realizes G where
  adjacent u i := (e u i).property
  bijective u := (e u).bijective

private noncomputable def toLabels {p : Pairing n} {G : SimpleGraph (Fin n)} (h : p.Realizes G) :
    NeighbourLabels G := fun u => Equiv.ofBijective _ (h.bijective u)

private noncomputable def fibreEquiv (G : SimpleGraph (Fin n)) :
    {p : Pairing n // p.Realizes G} ≃ NeighbourLabels G where
  toFun p := toLabels p.property
  invFun e := ⟨fromLabels e, fromLabels_realizes e⟩
  left_inv p := by
    apply Subtype.ext
    apply ext_partner
    funext a
    rcases a with ⟨u, i⟩
    refine Prod.ext ?_ ?_
    · rfl
    · let v := (p.val.partner (u, i)).1
      let a : G.neighborSet v := ⟨u, G.adj_symm (p.property.adjacent u i)⟩
      let e := toLabels p.property v
      change e.symm a = (p.val.partner (u, i)).2
      apply e.injective
      calc
        _ = a := e.apply_symm_apply a
        _ = _ := Subtype.ext (congrArg Prod.fst (p.val.involutive (u, i))).symm
  right_inv e := by
    funext u
    apply Equiv.ext
    intro i
    rfl

theorem count_simpleGraph_fibre (G : SimpleGraph (Fin n)) (hG : IsFiveRegular G) :
    ({p : Pairing n | p.simpleGraph = some G}).ncard = (Nat.factorial 5) ^ n := by
  classical
  have hset : {p : Pairing n | p.simpleGraph = some G} = {p : Pairing n | p.Realizes G} := by
    ext p
    exact simpleGraph_eq_some_iff p G
  have hlabel (u : Fin n) : Fintype.card (Fin 5 ≃ G.neighborSet u) = Nat.factorial 5 := by
    let e : G.neighborSet u ≃ Fin 5 := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
      exact hG u)
    calc
      _ = Fintype.card (Equiv.Perm (Fin 5)) := Fintype.card_congr (Equiv.equivCongr (.refl _) e)
      _ = _ := by rw [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
  rw [hset, ← Set.fintypeCard_eq_ncard]
  calc
    _ = Fintype.card (NeighbourLabels G) := Fintype.card_congr (fibreEquiv G)
    _ = _ := by simp [NeighbourLabels, Fintype.card_pi, hlabel]

end Pairing

/-- Pairings that induce a simple 5-regular graph. -/
def simplePairings (n : ℕ) : Set (Pairing n) :=
  {p | ∃ G : SimpleGraph (Fin n), IsFiveRegular G ∧ p.simpleGraph = some G}

/-- Simple pairings whose induced graph is 3-colourable. -/
def colourablePairings (n : ℕ) : Set (Pairing n) :=
  {p | ∃ G : SimpleGraph (Fin n),
    (IsFiveRegular G ∧ G.Colorable 3) ∧ p.simpleGraph = some G}

theorem col3Prob_eq_configuration_ratio (n : ℕ) :
    col3Prob n = ((colourablePairings n).ncard : ℝ) / (simplePairings n).ncard :=
  col3Prob_eq_pairing_ratio Pairing.simpleGraph
    (pow_ne_zero _ (Nat.factorial_ne_zero _)) Pairing.count_simpleGraph_fibre

/-- The uniform probability of an event in the configuration model. -/
noncomputable def pairingFraction {n : ℕ} (s : Set (Pairing n)) : ℝ :=
  (s.ncard : ℝ) / Fintype.card (Pairing n)

private theorem one_sub_eq_bad_pairing_ratio {n : ℕ}
    (hs : 0 < pairingFraction (simplePairings n)) :
    1 - col3Prob n = pairingFraction (simplePairings n \ colourablePairings n) /
      pairingFraction (simplePairings n) := by
  have hsub : colourablePairings n ⊆ simplePairings n :=
    fun _ ⟨G, hG, hp⟩ => ⟨G, hG.1, hp⟩
  have hsimple : ((simplePairings n).ncard : ℝ) ≠ 0 := by
    intro h
    simp [pairingFraction, h] at hs
  have htotal : (Fintype.card (Pairing n) : ℝ) ≠ 0 := by
    intro h
    simp [pairingFraction, h] at hs
  rw [col3Prob_eq_configuration_ratio, pairingFraction, pairingFraction,
    Set.cast_ncard_sdiff hsub (Set.toFinite _)]
  field_simp

open Filter Topology

/-- Simplicity bounded away from zero and a vanishing bad-pairing fraction imply E060. -/
theorem claim_of_configuration_estimates {c : ℝ} (hc : 0 < c)
    (hsimple : ∀ᶠ m : ℕ in atTop, c ≤ pairingFraction (simplePairings (2 * m)))
    (hbad : Tendsto (fun m : ℕ =>
        pairingFraction (simplePairings (2 * m) \ colourablePairings (2 * m))) atTop (𝓝 0)) :
    Claim := by
  have hzero : Tendsto (fun m : ℕ => 1 - col3Prob (2 * m)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using hbad.div_const c)
    · exact Eventually.of_forall fun m => sub_nonneg.mpr (col3Prob_le_one (2 * m))
    · filter_upwards [hsimple] with m hm
      rw [one_sub_eq_bad_pairing_ratio (hc.trans_le hm)]
      apply div_le_div_of_nonneg_left _ hc hm
      unfold pairingFraction
      positivity
  simpa [Claim] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end OpenProblems.QEDE060
