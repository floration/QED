import Mathlib.Data.Fintype.CardEmbedding
import Solutions.QEDE060.MarkedRainbowPairings

/-!
# Placements of a fixed cycle colour type

Choose the graph vertices injectively within each prescribed colour
class and then choose the two ordered slots at each vertex.
-/

namespace OpenProblems.QEDE060.Rainbow

variable {ι : Type*} {m : ℕ}

/-- An injective placement of vertices and two slots at each placed vertex. -/
abbrev ColourPlacement (ι : Type*) (m : ℕ) :=
  (ι ↪ Fin 3 × Fin (2*m)) × (ι → Bool ↪ Fin 5)

abbrev PlacementOf (colour : ι → Fin 3) (m : ℕ) :=
  {l : ColourPlacement ι m // ∀ j, (l.1 j).1 = colour j}

abbrev Fibre (colour : ι → Fin 3) (c : Fin 3) := {i : ι // colour i = c}

def fibreOf {colour : ι → Fin 3} (l : PlacementOf colour m) (c : Fin 3) :
    Fibre colour c ↪ Fin (2*m) :=
  ⟨fun i => (l.val.1 i.val).2, by
    intro i j h
    apply Subtype.ext
    apply l.val.1.injective
    have hi : (l.val.1 i.val).1 = c := (l.property i.val).trans i.property
    have hj : (l.val.1 j.val).1 = c := (l.property j.val).trans j.property
    exact Prod.ext (hi.trans hj.symm) h⟩

private theorem fibre_eval {colour : ι → Fin 3} (l : ∀ c, Fibre colour c ↪ Fin (2*m))
    (i : ι) {c : Fin 3} (hc : colour i = c) : l (colour i) ⟨i,rfl⟩ = l c ⟨i,hc⟩ := by
  subst c
  rfl

private def assemble {colour : ι → Fin 3} (l : ∀ c, Fibre colour c ↪ Fin (2*m)) :
    ι ↪ Fin 3 × Fin (2*m) :=
  ⟨fun i => (colour i,l (colour i) ⟨i,rfl⟩), by
    intro i j h
    have hcol : colour i = colour j := congrArg Prod.fst h
    have hv : l (colour i) ⟨i,rfl⟩ = l (colour j) ⟨j,rfl⟩ :=
      congrArg (fun z : Fin 3 × Fin (2*m) => z.2) h
    rw [fibre_eval l j hcol.symm] at hv
    exact congrArg Subtype.val ((l (colour i)).injective hv)⟩

/-- Label each colour fibre independently, with all slot labels kept. -/
def placementEquiv (colour : ι → Fin 3) (m : ℕ) :
    PlacementOf colour m ≃ ((∀ c, Fibre colour c ↪ Fin (2*m)) × (ι → Bool ↪ Fin 5)) where
  toFun l := (fibreOf l,l.val.2)
  invFun x := ⟨(assemble x.1,x.2),fun _ => rfl⟩
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      exact Prod.ext (l.property i).symm rfl
    · rfl
  right_inv x := by
    apply Prod.ext
    · funext c
      apply Function.Embedding.ext
      intro i
      exact fibre_eval x.1 i.val i.property
    · rfl

/-- Exact number of placements of a fixed colour type. -/
theorem card_placement [Fintype ι] (colour : ι → Fin 3) (m : ℕ) :
    Nat.card (PlacementOf colour m) =
      20^(Fintype.card ι) * ∏ c, (2*m : ℕ).descFactorial (Nat.card (Fibre colour c)) := by
  classical
  rw [Nat.card_congr (placementEquiv colour m),Nat.card_prod,Nat.card_pi,Nat.card_pi]
  have hF (c : Fin 3) : Nat.card (Fibre colour c ↪ Fin (2*m)) =
      (2*m : ℕ).descFactorial (Nat.card (Fibre colour c)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,← Nat.card_eq_fintype_card]
  have hS : Nat.card (Bool ↪ Fin 5) = 20 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_bool]
    decide
  simp_rw [hF,hS]
  rw [Finset.prod_const,Finset.card_univ,mul_comm]

/-- Every abstract vertex position belongs to one colour fibre. -/
theorem sum_card_colour_fibres [Fintype ι] (colour : ι → Fin 3) :
    (∑ c, Nat.card (Fibre colour c)) = Fintype.card ι := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv colour)
  rw [Nat.card_sigma,Nat.card_eq_fintype_card (α := ι)] at h
  exact h

end OpenProblems.QEDE060.Rainbow
