import Solutions.QEDE060.Model

/-!
# Transfer from pairings to simple graphs

The uniform law on simple 5-regular graphs is obtained by restricting the
pairing law to simple graphs. This is the finite counting identity for
that transfer. Its equal-fibre hypothesis is the separate enumeration of
the pairings above each graph.
-/

namespace OpenProblems.QEDE060

open Finset

private theorem count_pairing_fibres {α : Type*} [Fintype α] {n k : ℕ}
    (f : α → Option (SimpleGraph (Fin n))) (s : Set (SimpleGraph (Fin n)))
    (hf : ∀ G ∈ s, ({p : α | f p = some G}).ncard = k) :
    ({p : α | ∃ G ∈ s, f p = some G}).ncard = s.ncard * k := by
  classical
  let t := s.toFinset.image (some : SimpleGraph (Fin n) → Option (SimpleGraph (Fin n)))
  have hfilter :
      ({p : α | ∃ G ∈ s, f p = some G}).toFinset = univ.filter (fun p => f p ∈ t) := by
    ext p
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, t, mem_image]
    exact ⟨fun ⟨G, hG, hp⟩ => ⟨G, hG, hp.symm⟩,
      fun ⟨G, hG, hp⟩ => ⟨G, hG, hp.symm⟩⟩
  calc
    _ = (univ.filter (fun p => f p ∈ t)).card := by
      rw [Set.ncard_eq_toFinset_card', hfilter]
    _ = ∑ g ∈ t, (univ.filter (fun p => f p = g)).card :=
      (sum_card_fiberwise_eq_card_filter univ t f).symm
    _ = ∑ G ∈ s.toFinset, k := by
      rw [show t = s.toFinset.image some from rfl,
        sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
      apply sum_congr rfl
      intro G hG
      have h : ({p : α | f p = some G}).toFinset = univ.filter (fun p => f p = some G) := by
        ext p
        simp
      rw [← h, ← Set.ncard_eq_toFinset_card']
      exact hf G (by simpa using hG)
    _ = _ := by simp [Set.ncard_eq_toFinset_card']

/-- Conditioning on the pairings over simple graphs gives the exact target probability. -/
theorem col3Prob_eq_pairing_ratio {α : Type*} [Fintype α] {n k : ℕ}
    (f : α → Option (SimpleGraph (Fin n))) (hk : k ≠ 0)
    (hf : ∀ G, IsFiveRegular G → ({p : α | f p = some G}).ncard = k) :
    col3Prob n =
      (({p : α | ∃ G : SimpleGraph (Fin n),
        (IsFiveRegular G ∧ G.Colorable 3) ∧ f p = some G}).ncard : ℝ) /
      (({p : α | ∃ G : SimpleGraph (Fin n), IsFiveRegular G ∧ f p = some G}).ncard : ℝ) := by
  have hg := count_pairing_fibres f {G | IsFiveRegular G ∧ G.Colorable 3}
    (fun G hG => hf G hG.1)
  have ha := count_pairing_fibres f {G | IsFiveRegular G} hf
  simp only [Set.mem_ofPred_eq] at hg ha
  rw [hg, ha, Nat.cast_mul, Nat.cast_mul]
  unfold col3Prob
  exact (mul_div_mul_right _ _ (by exact_mod_cast hk)).symm

end OpenProblems.QEDE060
