import Solutions.QEDE060.PairingCount
import Solutions.QEDE060.PairingEdgeSampling
import Solutions.QEDE060.PairingSimplicity
import Mathlib.Logic.Equiv.Fintype

/-!
# Conditioning on prescribed labelled edges

All ordered, oriented lists of vertex-disjoint edges have the same number of
completions in any invariant family of pairings. Counting the lists in the
other order compares this conditioned family with the unconditioned one.
-/

open Finset

namespace OpenProblems.QEDE060.CentralEdgeConditioning

private abbrev Stub (n : ℕ) := Fin n × Fin 5

abbrev Labels (n j : ℕ) :=
  {a : Fin j × Bool → Stub n // Function.Injective (fun i => (a i).1)}

def Contains {n j : ℕ} (a : Labels n j) (p : Pairing n) : Prop :=
  ∀ i, p.partner (a.val (i, false)) = a.val (i, true)

private noncomputable def stubRelabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin 5)) : Equiv.Perm (Stub n) where
  toFun x := (σ x.1, τ x.1 x.2)
  invFun x := (σ.symm x.1, (τ (σ.symm x.1)).symm x.2)
  left_inv := by rintro ⟨v,i⟩; simp
  right_inv := by rintro ⟨v,i⟩; simp

private def relabelPairing {n : ℕ} (e : Equiv.Perm (Stub n)) (p : Pairing n) : Pairing n where
  partner x := e (p.partner (e.symm x))
  involutive x := by simp only [e.symm_apply_apply, p.involutive _, e.apply_symm_apply]
  no_fixed x h := p.no_fixed (e.symm x) (e.injective (h.trans (e.apply_symm_apply x).symm))

noncomputable def relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin 5)) : Equiv.Perm (Pairing n) where
  toFun := relabelPairing (stubRelabel σ τ)
  invFun := relabelPairing (stubRelabel σ τ).symm
  left_inv p := (Pairing.equivPerfect n).injective (Subtype.ext (Equiv.ext fun x => by simp [relabelPairing, Pairing.equivPerfect]))
  right_inv p := (Pairing.equivPerfect n).injective (Subtype.ext (Equiv.ext fun x => by simp [relabelPairing, Pairing.equivPerfect]))

private theorem relabel_partner {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 5))
    (p : Pairing n) (x : Stub n) :
    (relabel σ τ p).partner (stubRelabel σ τ x) = stubRelabel σ τ (p.partner x) := by
  change (stubRelabel σ τ) (p.partner ((stubRelabel σ τ).symm (stubRelabel σ τ x))) = _
  rw [Equiv.symm_apply_apply]

private theorem exists_relabel_labels {n j : ℕ} (a b : Labels n j) :
    ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 5)),
      ∀ i, stubRelabel σ τ (a.val i) = b.val i := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i => (a.val i).1) (fun i => (b.val i).1)
    a.property b.property
  let τ (v : Fin n) : Equiv.Perm (Fin 5) := if hv : ∃ i, (a.val i).1 = v then
      Equiv.swap (a.val (Classical.choose hv)).2 (b.val (Classical.choose hv)).2 else Equiv.refl _
  refine ⟨σ, τ, fun i => Prod.ext (hσ i) ?_⟩
  have hv : ∃ k, (a.val k).1 = (a.val i).1 := ⟨i, rfl⟩
  have hi := a.property (Classical.choose_spec hv)
  change τ (a.val i).1 (a.val i).2 = (b.val i).2
  dsimp only [τ]
  rw [dif_pos hv, hi, Equiv.swap_apply_left]

/-- The properties of being simple and 3-colourable are invariant under
independent relabelling of vertices and of their half-edges. -/
def Invariant {n : ℕ} (S : Set (Pairing n)) : Prop :=
  ∀ σ τ p, relabel σ τ p ∈ S ↔ p ∈ S

private theorem relabel_realizes {n : ℕ} {p : Pairing n} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 5)) (h : p.Realizes G) :
    (relabel σ τ p).Realizes (G.comap σ.symm) := by
  let q := relabel σ τ p
  have hvertex (v : Fin n) (i : Fin 5) :
      (q.partner (σ v, τ v i)).1 = σ (p.partner (v,i)).1 :=
    congrArg Prod.fst (relabel_partner σ τ p (v,i))
  have hadj (v : Fin n) (i : Fin 5) : (G.comap σ.symm).Adj v (q.partner (v,i)).1 := by
    change G.Adj (σ.symm v) (σ.symm (q.partner (v,i)).1)
    obtain ⟨w, rfl⟩ := σ.surjective v
    obtain ⟨k, rfl⟩ := (τ w).surjective i
    rw [hvertex, σ.symm_apply_apply, σ.symm_apply_apply]
    exact h.adjacent w k
  refine ⟨hadj, ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := σ.surjective v
  constructor
  · intro i j hij
    obtain ⟨k, rfl⟩ := (τ w).surjective i
    obtain ⟨l, rfl⟩ := (τ w).surjective j
    have he := congrArg Subtype.val hij
    change (q.partner (σ w, τ w k)).1 = (q.partner (σ w, τ w l)).1 at he
    rw [hvertex, hvertex] at he
    exact congrArg (τ w) ((h.bijective w).injective (Subtype.ext (σ.injective he)))
  · intro a
    have ha : G.Adj w (σ.symm a.val) := by
      have ha := a.property
      change G.Adj (σ.symm (σ w)) (σ.symm a.val) at ha
      rwa [σ.symm_apply_apply] at ha
    obtain ⟨i, hi⟩ := (h.bijective w).surjective ⟨σ.symm a.val, ha⟩
    refine ⟨τ w i, Subtype.ext ?_⟩
    change (q.partner (σ w, τ w i)).1 = a.val
    have he : (p.partner (w,i)).1 = σ.symm a.val := congrArg Subtype.val hi
    rw [hvertex, he, σ.apply_symm_apply]

private theorem realized_fiveRegular {n : ℕ} {p : Pairing n} {G : SimpleGraph (Fin n)}
    (h : p.Realizes G) : IsFiveRegular G := by
  intro v
  let e := Equiv.ofBijective _ (h.bijective v)
  exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr e.symm).trans (Nat.card_fin 5))

private theorem relabel_inverse_exists {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin 5)) (p : Pairing n) :
    relabel σ.symm (fun v => (τ (σ.symm v)).symm) (relabel σ τ p) = p := by
  apply (Pairing.equivPerfect n).injective
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨v,i⟩
  change (relabel σ.symm (fun w => (τ (σ.symm w)).symm) (relabel σ τ p)).partner (v,i) = p.partner (v,i)
  let σ' := σ.symm
  let τ' (w : Fin n) := (τ (σ.symm w)).symm
  have he (x : Stub n) : stubRelabel σ' τ' (stubRelabel σ τ x) = x :=
    (stubRelabel σ τ).symm_apply_apply x
  rw [← he (v,i), relabel_partner, relabel_partner, he, he]

theorem simple_invariant (n : ℕ) : Invariant (simplePairings n) := by
  have forward (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 5)) (p : Pairing n)
      (hp : p ∈ simplePairings n) : relabel σ τ p ∈ simplePairings n := by
    obtain ⟨G, _, hG⟩ := hp
    have h := relabel_realizes σ τ ((p.simpleGraph_eq_some_iff G).mp hG)
    exact ⟨_, realized_fiveRegular h, ((relabel σ τ p).simpleGraph_eq_some_iff _).mpr h⟩
  intro σ τ p
  refine ⟨fun h => ?_, forward σ τ p⟩
  have he := forward σ.symm (fun v => (τ (σ.symm v)).symm) _ h
  rwa [relabel_inverse_exists] at he

theorem colourable_invariant (n : ℕ) : Invariant (colourablePairings n) := by
  have forward (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 5)) (p : Pairing n)
      (hp : p ∈ colourablePairings n) : relabel σ τ p ∈ colourablePairings n := by
    obtain ⟨G, ⟨_, ⟨C⟩⟩, hG⟩ := hp
    have h := relabel_realizes σ τ ((p.simpleGraph_eq_some_iff G).mp hG)
    let C' : (G.comap σ.symm).Coloring (Fin 3) := .mk (fun v => C (σ.symm v)) (fun e => C.valid e)
    exact ⟨_, ⟨realized_fiveRegular h, ⟨C'⟩⟩, ((relabel σ τ p).simpleGraph_eq_some_iff _).mpr h⟩
  intro σ τ p
  refine ⟨fun h => ?_, forward σ τ p⟩
  have he := forward σ.symm (fun v => (τ (σ.symm v)).symm) _ h
  rwa [relabel_inverse_exists] at he

noncomputable def labelledCount {n j : ℕ} (S : Set (Pairing n)) (a : Labels n j) : ℕ :=
  Nat.card {p : Pairing n // p ∈ S ∧ Contains a p}

private theorem labelledCount_eq {n j : ℕ} {S : Set (Pairing n)} (hS : Invariant S)
    (a b : Labels n j) : labelledCount S a = labelledCount S b := by
  obtain ⟨σ, τ, hab⟩ := exists_relabel_labels a b
  have rel (p : Pairing n) : (p ∈ S ∧ Contains a p) ↔ (relabel σ τ p ∈ S ∧ Contains b (relabel σ τ p)) := by
    rw [hS]
    refine and_congr_right (fun _ => ?_)
    unfold Contains
    simp_rw [← hab, relabel_partner, Equiv.apply_eq_iff_eq]
  exact Nat.card_congr ((relabel σ τ).subtypeEquiv rel)

noncomputable def markCount {n j : ℕ} (p : Pairing n) : ℕ :=
  Nat.card {a : Labels n j // Contains a p}

open Classical in
theorem count_marked_pairings {n j : ℕ} {S : Set (Pairing n)} (hS : Invariant S) (a : Labels n j) :
    Nat.card (Labels n j) * labelledCount S a = ∑ p : S, markCount (j := j) p.val := by
  classical
  let e : (Σ b : Labels n j, {p : Pairing n // p ∈ S ∧ Contains b p}) ≃
      (Σ p : S, {b : Labels n j // Contains b p.val}) := {
    toFun := fun ⟨b, p⟩ => ⟨⟨p.val,p.property.1⟩,⟨b,p.property.2⟩⟩
    invFun := fun ⟨p, b⟩ => ⟨b.val,⟨p.val,p.property,b.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  have heq : ∑ b : Labels n j, labelledCount S b = ∑ p : S, markCount (j := j) p.val := by
    simpa only [labelledCount, markCount, Nat.card_eq_fintype_card, Fintype.card_sigma] using h
  simp_rw [labelledCount_eq hS _ a] at heq
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id] using heq

open MarkedEdgeSampling (Edge edgeOf endpoint endpointEquiv endpoint_vertices_injective
  partner_endpoint ShareVertex Bad Sample probability probability_restriction_error shareVertex_card_le)

/-- The probability of a labelled edge constraint in a uniformly sampled
pairing with the central pairs prescribed. -/
noncomputable def centeredFraction {n j : ℕ} (a : Labels n j) (S : Set (Pairing n)) : ℝ :=
  (labelledCount S a : ℝ) / labelledCount Set.univ a

private theorem markCount_le {n j : ℕ} (p : Pairing n) :
    markCount (j := j) p ≤ (5 * n)^j := by
  let f (z : {a : Labels n j // Contains a p}) (i : Fin j) := z.val.val (i, false)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext z
    rcases z with ⟨i, c⟩
    cases c
    · exact congrFun hab i
    · exact (a.property i).symm.trans ((congrArg p.partner (congrFun hab i)).trans (b.property i))
  have hc := Nat.card_le_card_of_injective f hf
  simpa [markCount, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.mul_comm] using hc

private theorem markCount_eq_good_samples {n j : ℕ} {p : Pairing n}
    (hp : p ∈ simplePairings n) :
    markCount (j := j) p = Nat.card {f : Sample j (Edge p) // ¬Bad (fun _ => False) ShareVertex f} * 2^j := by
  classical
  let f (z : {a : Labels n j // Contains a p}) : Sample j (Edge p) := fun i => edgeOf p (z.val.val (i, false))
  have he (z : {a : Labels n j // Contains a p}) (i : Fin j) :
      ∃ c : Bool, ∀ b : Bool, endpoint (f z i) (if b then !c else c) = z.val.val (i, b) := by
    obtain ⟨⟨e,c⟩, h⟩ := (endpointEquiv p).surjective (z.val.val (i, false))
    change endpoint e c = z.val.val (i, false) at h
    have hef : e = f z i := by simpa using congrArg (edgeOf p) h
    subst e
    refine ⟨c, fun b => ?_⟩
    cases b
    · exact h
    · simpa only [if_true, Bool.true_eq, ← partner_endpoint, h] using z.property i
  have hf (z : {a : Labels n j // Contains a p}) : ¬Bad (fun _ => False) ShareVertex (f z) := by
    rintro (⟨_, h⟩ | ⟨i,k,hik,b,c,h⟩)
    · exact h
    obtain ⟨x, hx⟩ := he z i
    obtain ⟨y, hy⟩ := he z k
    have hs (r s : Bool) : (if decide (r ≠ s) then !s else s) = r := by cases r <;> cases s <;> decide
    have hbi := (congrArg Prod.fst (hx (decide (b ≠ x)))).symm
    have hck := (congrArg Prod.fst (hy (decide (c ≠ y))))
    rw [hs] at hbi hck
    exact hik (congrArg Prod.fst (z.val.property (hbi.trans (h.trans hck))))
  let make (g : {f : Sample j (Edge p) // ¬Bad (fun _ => False) ShareVertex f}) (c : Fin j → Bool) :
      {a : Labels n j // Contains a p} := by
    let a (z : Fin j × Bool) := endpoint (g.val z.1) (if z.2 then !(c z.1) else c z.1)
    have hloop (i : Fin j) : (endpoint (g.val i) false).1 ≠ (endpoint (g.val i) true).1 := by
      intro h
      exact (Pairing.mem_simplePairings_iff_incidence p).mp hp |>.1 _ _ h.symm
    have hig := endpoint_vertices_injective (S := ∅) (f := g.val) (by simpa [Bad, MarkedEdgeSampling.Touches] using g.property) hloop
    have ha : Function.Injective (fun z => (a z).1) := by
      rintro ⟨i,b⟩ ⟨k,d⟩ h
      have he := hig (a₁ := (i, if b then !(c i) else c i))
        (a₂ := (k, if d then !(c k) else c k)) h
      have hi : i = k := congrArg Prod.fst he
      subst k
      refine Prod.ext (show i = i from rfl) ?_
      have hb := congrArg Prod.snd he
      cases b <;> cases d <;> cases c i <;> simp_all
    exact ⟨⟨a, ha⟩, fun i => partner_endpoint (g.val i) (c i)⟩
  have hmake : Function.Bijective (fun z : {f : Sample j (Edge p) // ¬Bad (fun _ => False) ShareVertex f} ×
      (Fin j → Bool) => make z.1 z.2) := by
    constructor
    · rintro ⟨g,b⟩ ⟨h,c⟩ heq
      have heq' (i : Fin j) : endpoint (g.val i) (b i) = endpoint (h.val i) (c i) :=
        congrArg (fun z : {a : Labels n j // Contains a p} => z.val.val (i,false)) heq
      have heq'' (i : Fin j) : (g.val i, b i) = (h.val i, c i) := (endpointEquiv p).injective (heq' i)
      exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (heq'' i)))
        (funext fun i => congrArg Prod.snd (heq'' i))
    · intro z
      let c (i : Fin j) := Classical.choose (he z i)
      refine ⟨(⟨f z, hf z⟩, c), Subtype.ext (Subtype.ext (funext ?_))⟩
      rintro ⟨i,b⟩
      exact Classical.choose_spec (he z i) b
  rw [markCount, ← Nat.card_congr (Equiv.ofBijective _ hmake), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

private theorem normalized_markCount_ge {n j : ℕ} (hn : 0 < n) {p : Pairing n}
    (hp : p ∈ simplePairings n) :
    1 - (20 * (j : ℝ)^2) / (5 * (n : ℝ)) ≤ (markCount (j := j) p : ℝ) / (5 * (n : ℝ))^j := by
  classical
  let E := Fintype.card (Edge p)
  have hE := MarkedEdgeSampling.twice_card_edge p
  have hEpos : 0 < E := by dsimp [E]; omega
  have hEq : 2 * (E : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hE
  have hf : Nat.card {e : Edge p // (fun _ : Edge p => False) e} ≤ 0 := by simp
  have h := (probability_restriction_error (j := j) (fun _ : Sample j (Edge p) => True)
    (fun _ => False) ShareVertex hEpos hf shareVertex_card_le).2
  simp only [Nat.mul_zero, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hone : probability (fun _ : Sample j (Edge p) => True) = 1 := by
    rw [probability, MarkedEdgeSampling.sampleCount, Nat.card_eq_fintype_card, Fintype.card_subtype_true,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_self]
    positivity
  rw [hone] at h
  have hR : probability (fun f : Sample j (Edge p) => True ∧ ¬Bad (fun _ => False) ShareVertex f) =
      (markCount (j := j) p : ℝ) / (5 * (n : ℝ))^j := by
    simp only [true_and, probability, MarkedEdgeSampling.sampleCount]
    rw [markCount_eq_good_samples hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hEq, mul_pow,
      mul_comm ((2 : ℝ)^j), mul_div_mul_right _ _ (by positivity : (2 : ℝ)^j ≠ 0)]
  rw [hR] at h
  have hr : (20 * (j : ℝ)^2) / (5 * (n : ℝ)) = (j : ℝ)^2 * 10 / E := by
    rw [← hEq]
    field_simp
    ring
  rw [hr]
  linarith

/-- Conditioning on finitely many vertex-disjoint edges preserves a lower
bound on the probability of a simple invariant event, up to a uniform error. -/
theorem fraction_le_centered {n j : ℕ} (a : Labels n j) {S : Set (Pairing n)}
    (hS : Invariant S) (hs : S ⊆ simplePairings n) (hn : 0 < n)
    (hcenter : 0 < labelledCount Set.univ a) :
    (1 - 20 * (j : ℝ)^2 / (5 * (n : ℝ))) * ((S.ncard : ℝ) / Nat.card (Pairing n)) ≤ centeredFraction a S := by
  classical
  let M := (5 * (n : ℝ))^j
  let N := (Nat.card (Pairing n) : ℝ)
  let L := 1 - 20 * (j : ℝ)^2 / (5 * (n : ℝ))
  let K := (Nat.card (Labels n j) : ℝ)
  let B := (labelledCount S a : ℝ)
  let T := (labelledCount Set.univ a : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 < T := by dsimp [T]; exact_mod_cast hcenter
  have hN : 0 < N := by
    have h := Nat.card_le_card_of_injective
      (fun p : {p : Pairing n // p ∈ (Set.univ : Set (Pairing n)) ∧ Contains a p} => p.val) Subtype.val_injective
    have hn' := hcenter.trans_le h
    dsimp [N]
    exact_mod_cast hn'
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hleft : ((S.ncard : ℝ) * (L * M)) ≤ K * B := by
    have he := count_marked_pairings hS a
    have he' : K * B = ∑ p : S, (markCount (j := j) p.val : ℝ) := by
      dsimp [K, B]
      exact_mod_cast he
    rw [he']
    calc
      _ = ∑ _p : S, L * M := by rw [sum_const, nsmul_eq_mul, card_univ, Set.fintypeCard_eq_ncard]
      _ ≤ _ := sum_le_sum fun p _ => (le_div_iff₀ hM).mp (normalized_markCount_ge hn (hs p.property))
  have hright : K * T ≤ N * M := by
    have count_le (U : Set (Pairing n)) (hU : Invariant U) :
        Nat.card (Labels n j) * labelledCount U a ≤ U.ncard * (5*n)^j := by
      rw [count_marked_pairings hU a]
      calc
        _ ≤ ∑ _p : U, (5*n)^j := sum_le_sum fun p _ => markCount_le p.val
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Set.fintypeCard_eq_ncard, Nat.cast_id]
    have he := count_le Set.univ (fun _ _ _ => iff_of_true trivial trivial)
    dsimp [K, T, N, M]
    rw [Set.ncard_univ] at he
    exact_mod_cast he
  change L * ((S.ncard : ℝ) / N) ≤ B / T
  have hmul := hleft.trans (show K * B ≤ N * M * (B / T) by
    calc
      K * B = (K * T) * (B / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hright (div_nonneg hB hT.le))
  apply le_of_mul_le_mul_right _ (mul_pos hN hM)
  calc
    L * ((S.ncard : ℝ) / N) * (N * M) = (S.ncard : ℝ) * (L * M) := by field_simp
    _ ≤ N * M * (B / T) := hmul
    _ = (B / T) * (N * M) := mul_comm _ _

end OpenProblems.QEDE060.CentralEdgeConditioning
