namespace QEDQ7Proof

open Finset Function

variable {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]

-- Length of the longest strictly increasing subsequence of `f` ending at index `i`.
open scoped Classical in
noncomputable def incLen (f : α → β) (i : α) : ℕ :=
  ((univ : Finset (Finset α)).filter
    (fun t : Finset α => IsGreatest (t : Set α) i ∧ StrictMonoOn f (t : Set α))).sup card

theorem exists_incLen (f : α → β) (i : α) :
    ∃ t : Finset α, IsGreatest (t : Set α) i ∧ StrictMonoOn f (t : Set α) ∧
      t.card = incLen f i := by
  classical
  have hne : ((univ : Finset (Finset α)).filter
      (fun t : Finset α => IsGreatest (t : Set α) i ∧ StrictMonoOn f (t : Set α))).Nonempty :=
    ⟨{i}, by simp⟩
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup _ hne card
  simp only [mem_filter, mem_univ, true_and] at ht
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [incLen, h]

theorem le_incLen (f : α → β) {i : α} {t : Finset α} (h1 : IsGreatest (t : Set α) i)
    (h2 : StrictMonoOn f (t : Set α)) : t.card ≤ incLen f i := by
  classical
  unfold incLen
  exact le_sup (f := card) (by simp [h1, h2])

theorem one_le_incLen (f : α → β) (i : α) : 1 ≤ incLen f i := by
  simpa using le_incLen f (t := {i}) (by simp) (by simp)

theorem incLen_lt (f : α → β) {i j : α} (hij : i < j) (hf : f i < f j) :
    incLen f i < incLen f j := by
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_incLen f i
  have hlt : ∀ x ∈ t, x < j := fun x hx => (ht1.2 hx).trans_lt hij
  have hj : j ∉ t := fun h => lt_irrefl _ (hlt j h)
  have h1 : IsGreatest ((insert j t : Finset α) : Set α) j := by
    refine ⟨by simp, ?_⟩
    intro x hx
    rw [coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (hlt x hx).le
  have h2 : StrictMonoOn f ((insert j t : Finset α) : Set α) := by
    rw [coe_insert, strictMonoOn_insert_iff_of_forall_le (fun x hx => (hlt x hx).le)]
    refine ⟨fun x hx _ => ?_, ht2⟩
    exact (ht2.monotoneOn hx ht1.1 (ht1.2 hx)).trans_lt hf
  have := le_incLen f h1 h2
  rw [card_insert_of_notMem hj, ht3] at this
  omega

theorem erdos_szekeres_gen {r s : ℕ} {f : α → β} (hn : r * s < Fintype.card α)
    (hf : Injective f) :
    (∃ t : Finset α, r < t.card ∧ StrictMonoOn f (t : Set α)) ∨
      ∃ t : Finset α, s < t.card ∧ StrictAntiOn f (t : Set α) := by
  classical
  by_cases h : ∃ i, r < incLen f i ∨ s < incLen (β := βᵒᵈ) f i
  · obtain ⟨i, hi | hi⟩ := h
    · obtain ⟨t, -, ht2, ht3⟩ := exists_incLen f i
      exact Or.inl ⟨t, ht3 ▸ hi, ht2⟩
    · obtain ⟨t, -, ht2, ht3⟩ := exists_incLen (β := βᵒᵈ) f i
      exact Or.inr ⟨t, ht3 ▸ hi, ht2⟩
  push Not at h
  let g : α → ℕ × ℕ := fun i => (incLen f i, incLen (β := βᵒᵈ) f i)
  have hmaps : Set.MapsTo g (univ : Finset α) (Icc 1 r ×ˢ Icc 1 s : Finset (ℕ × ℕ)) := by
    intro i _
    simp only [g, coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨one_le_incLen f i, (h i).1⟩, ⟨one_le_incLen (β := βᵒᵈ) f i, (h i).2⟩⟩
  have hinj : Set.InjOn g (univ : Finset α) := by
    intro i _ j _ hg
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rcases lt_or_gt_of_ne (hf.ne hij) with hfl | hfl
      · exact (incLen_lt f hlt hfl).ne congr($hg.1)
      · exact (incLen_lt (β := βᵒᵈ) f hlt hfl).ne congr($hg.2)
    · rcases lt_or_gt_of_ne (hf.ne hij) with hfl | hfl
      · exact (incLen_lt (β := βᵒᵈ) f hlt hfl).ne congr($hg.2).symm
      · exact (incLen_lt f hlt hfl).ne congr($hg.1).symm
  have := card_le_card_of_injOn g hmaps hinj
  simp at this
  omega

end QEDQ7Proof

theorem solution : OpenProblems.QEDQ7.Claim := by
  intro r s f hf
  have hn : r * s < Fintype.card (Fin (r * s + 1)) := by simp
  rcases QEDQ7Proof.erdos_szekeres_gen hn hf with ⟨t, ht, hm⟩ | ⟨t, ht, hm⟩
  · obtain ⟨u, hu, hc⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ t.card by omega)
    exact Or.inl ⟨u, hc, hm.mono (Finset.coe_subset.2 hu)⟩
  · obtain ⟨u, hu, hc⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ t.card by omega)
    exact Or.inr ⟨u, hc, hm.mono (Finset.coe_subset.2 hu)⟩
