import Solutions.QEDE060.PairingEdgeSampling
import Solutions.QEDE060.MarkedCycleProfileLimit
import Solutions.QEDE060.MarkedEdgeTypes

/-!
# Orientations of ordered edge marks

For each choice of distinct marked edges in a pairing there are exactly two
orientations per edge. The surgery experiments use the oriented form.
-/

open Finset
open scoped Topology

namespace OpenProblems.QEDE060.OrientedMarked

open MarkedEdgeSampling (Edge edgeOf endpoint endpointEquiv endpoint_false endpoint_true partner_endpoint)

abbrev Stub (n : ℕ) := Fin n × Fin 5

abbrev Oriented (n j : ℕ) :=
  Σ a : Fin j × Bool ↪ Stub n, {p : Pairing n // ∀ i, p.partner (a (i,false)) = a (i,true)}

abbrev Sample (n j : ℕ) := Σ p : Pairing n, Fin j → Edge p

abbrev Distinct (n j : ℕ) := {s : Sample n j // Function.Injective s.2}

private def flipIf (b t : Bool) : Bool := if b then !t else t

private theorem flipIf_injective (t : Bool) : Function.Injective (fun b => flipIf b t) := by
  cases t <;> decide

private def fromSample {n j : ℕ} (p : Pairing n) (f : Fin j ↪ Edge p) (b : Fin j → Bool) : Oriented n j := by
  let a (z : Fin j × Bool) := endpoint (f z.1) (flipIf z.2 (b z.1))
  have ha : Function.Injective a := by
    rintro ⟨i,u⟩ ⟨k,v⟩ h
    have hs : (f i, flipIf u (b i)) = (f k, flipIf v (b k)) := (endpointEquiv p).injective h
    have hi : i = k := f.injective (congrArg Prod.fst hs)
    subst k
    exact Prod.ext rfl (flipIf_injective (b i) (congrArg Prod.snd hs))
  exact ⟨⟨a, ha⟩, ⟨p, fun i => partner_endpoint (f i) (b i)⟩⟩

private noncomputable def decodedFirst {n j : ℕ} (s : Oriented n j) (i : Fin j) : Edge s.2.val × Bool :=
  (endpointEquiv s.2.val).symm (s.1 (i,false))

private theorem decodedFirst_endpoint {n j : ℕ} (s : Oriented n j) (i : Fin j) :
    endpoint (decodedFirst s i).1 (decodedFirst s i).2 = s.1 (i,false) :=
  (endpointEquiv s.2.val).apply_symm_apply _

private theorem decodedFirst_endpoint_flip {n j : ℕ} (s : Oriented n j) (i : Fin j) (b : Bool) :
    endpoint (decodedFirst s i).1 (flipIf b (decodedFirst s i).2) = s.1 (i,b) := by
  cases b
  · exact decodedFirst_endpoint s i
  · change endpoint (decodedFirst s i).1 (!(decodedFirst s i).2) = s.1 (i,true)
    rw [← partner_endpoint, decodedFirst_endpoint]
    exact s.2.property i

private theorem decodedFirst_edge_injective {n j : ℕ} (s : Oriented n j) :
    Function.Injective (fun i => (decodedFirst s i).1) := by
  intro i k h
  have ht (i : Fin j) : (decodedFirst s i).1.val = s.1 (i, (decodedFirst s i).2) := by
    have he := decodedFirst_endpoint_flip s i (decodedFirst s i).2
    rw [show flipIf (decodedFirst s i).2 (decodedFirst s i).2 = false by cases (decodedFirst s i).2 <;> decide,
      endpoint_false] at he
    exact he
  exact congrArg Prod.fst (s.1.injective ((ht i).symm.trans ((congrArg Subtype.val h).trans (ht k))))

private theorem oriented_ext {n j : ℕ} (s t : Oriented n j) (ha : s.1 = t.1) (hp : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨a,p⟩
  rcases t with ⟨b,q⟩
  change a = b at ha
  subst b
  have h : p = q := Subtype.ext hp
  subst q
  rfl

/-- The oriented and unoriented models agree after the independent direction
of each selected edge is recorded. -/
noncomputable def orientedEquiv (n j : ℕ) : Oriented n j ≃ Distinct n j × (Fin j → Bool) := by
  let f (z : Distinct n j × (Fin j → Bool)) := fromSample z.1.val.1 ⟨z.1.val.2,z.1.property⟩ z.2
  refine (Equiv.ofBijective f ?_).symm
  constructor
  · rintro ⟨⟨⟨p,u⟩,hu⟩,b⟩ ⟨⟨⟨q,v⟩,hv⟩,c⟩ h
    have hp : p = q := congrArg (fun s : Oriented n j => s.2.val) h
    subst q
    have he (i : Fin j) : (u i, b i) = (v i, c i) := (endpointEquiv p).injective
      (congrArg (fun s : Oriented n j => s.1 (i,false)) h)
    have he₁ : u = v := funext fun i => congrArg Prod.fst (he i)
    subst v
    exact Prod.ext rfl (funext fun i => congrArg Prod.snd (he i))
  · intro s
    let z : Distinct n j := ⟨⟨s.2.val, fun i => (decodedFirst s i).1⟩, decodedFirst_edge_injective s⟩
    refine ⟨(z, fun i => (decodedFirst s i).2), ?_⟩
    have ha : (f (z, fun i => (decodedFirst s i).2)).1 = s.1 :=
      Function.Embedding.ext fun ⟨i,b⟩ => decodedFirst_endpoint_flip s i b
    exact oriented_ext _ _ ha rfl

/-- Forget the orientation of the marks. -/
noncomputable def forgetOrientation {n j : ℕ} (s : Oriented n j) : Sample n j :=
  (orientedEquiv n j s).1.val

@[simp] theorem forgetOrientation_pairing {n j : ℕ} (s : Oriented n j) :
    (forgetOrientation s).1 = s.2.val := by
  obtain ⟨z, rfl⟩ := (orientedEquiv n j).symm.surjective s
  unfold forgetOrientation
  rw [Equiv.apply_symm_apply]
  rfl

private theorem oriented_endpoint {n j : ℕ} (s : Oriented n j) (i : Fin j) (b : Bool) :
    endpoint ((forgetOrientation s).2 i) (flipIf b ((orientedEquiv n j s).2 i)) = s.1 (i,b) := by
  obtain ⟨z, rfl⟩ := (orientedEquiv n j).symm.surjective s
  unfold forgetOrientation
  rw [Equiv.apply_symm_apply]
  rfl

theorem edgeHasType_iff {n j : ℕ} (s : Oriented n j) (i : Fin j) (c : Fin n → Fin 3) (a b : Fin 3) :
    MarkedEdgeSampling.EdgeHasType c a b ((forgetOrientation s).2 i) ↔
      (c (s.1 (i,false)).1 = a ∧ c (s.1 (i,true)).1 = b) ∨
      (c (s.1 (i,true)).1 = a ∧ c (s.1 (i,false)).1 = b) := by
  have h₀ := oriented_endpoint s i false
  have h₁ := oriented_endpoint s i true
  cases h : (orientedEquiv n j s).2 i <;> simp only [h, flipIf, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, Bool.not_true] at h₀ h₁
  · rw [MarkedEdgeSampling.EdgeHasType, MarkedEdgeSampling.UnorderedType, h₀, h₁]
    tauto
  · rw [MarkedEdgeSampling.EdgeHasType, MarkedEdgeSampling.UnorderedType, h₀, h₁]
    tauto

/-- The probability of an oriented event can be bounded by that of its image,
with the orientation multiplicity accounted for uniformly. -/
theorem ncard_le_sample_ncard {n j : ℕ} {S : Set (Oriented n j)} {T : Set (Sample n j)}
    (h : ∀ s ∈ S, forgetOrientation s ∈ T) : S.ncard ≤ T.ncard * 2^j := by
  let f (s : S) : T × (Fin j → Bool) := ⟨⟨forgetOrientation s.val, h s.val s.property⟩, (orientedEquiv n j s.val).2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply (orientedEquiv n j).injective
    exact Prod.ext (Subtype.ext (congrArg (fun z : T × (Fin j → Bool) => z.1.val) hab))
      (congrArg (fun z : T × (Fin j → Bool) => z.2) hab)
  have hc := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc

private def distinctEquiv (n j : ℕ) : Distinct n j ≃ Σ p : Pairing n, Fin j ↪ Edge p where
  toFun s := ⟨s.val.1, ⟨s.val.2, s.property⟩⟩
  invFun s := ⟨⟨s.1, s.2⟩, s.2.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_oriented (m j : ℕ) : Nat.card (Oriented (6*m) j) =
    Fintype.card (Pairing (6*m)) * (15*m).descFactorial j * 2^j := by
  classical
  rw [Nat.card_congr (orientedEquiv _ _), Nat.card_prod, Nat.card_congr (distinctEquiv _ _), Nat.card_sigma,
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hc (p : Pairing (6*m)) : Nat.card (Fin j ↪ Edge p) = (15*m).descFactorial j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, MarkedEdgeSampling.card_edge_mulSix]
  simp_rw [hc, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ]

theorem card_sample (m j : ℕ) : Nat.card (Sample (6*m) j) =
    Fintype.card (Pairing (6*m)) * (15*m)^j := by
  classical
  rw [Nat.card_sigma]
  have hc (p : Pairing (6*m)) : Nat.card (Fin j → Edge p) = (15*m)^j := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, MarkedEdgeSampling.card_edge_mulSix]
  simp_rw [hc, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ]

/-- For every fixed number of marks, disjointness of the half-edge pairs has
asymptotically full probability in the sampled list. -/
theorem tendsto_card_sample_div_oriented (j : ℕ) :
    Filter.Tendsto (fun m => ((Nat.card (Sample (6*m) j) : ℝ) * (2 : ℝ)^j) /
      Nat.card (Oriented (6*m) j)) Filter.atTop (𝓝 1) := by
  open Filter in
  have h := (MarkedRainbowCoefficient.tendsto_descFactorial_scaled 15 j (by decide)).inv₀
    (by positivity : ((15 : ℝ)^j) ≠ 0)
  have h' := h.const_mul ((15 : ℝ)^j)
  simp only [← div_eq_mul_inv, Nat.cast_ofNat, div_self (by positivity : ((15 : ℝ)^j) ≠ 0)] at h'
  refine h'.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  rw [card_sample, card_oriented, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_pow]
  have hp : (Fintype.card (Pairing (6*m)) : ℝ) ≠ 0 := by
    have hcard : Fintype.card (Fin (6*m) × Fin 5) = 2 * (15*m) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
    have hpos : 0 < Fintype.card (Pairing (6*m)) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (Pairing.equivPerfect (6*m)),
        PerfectPairing.card_eq_prod_odd hcard]
      exact prod_pos fun i _ => by omega
    exact_mod_cast hpos.ne'
  let C := (Fintype.card (Pairing (6*m)) : ℝ)
  let D := ((15*m).descFactorial j : ℝ)
  change (15 : ℝ)^j / (D / (m : ℝ)^j) =
    C * ((15 : ℝ)^j * (m : ℝ)^j) * (2 : ℝ)^j / (C * D * (2 : ℝ)^j)
  rw [mul_right_comm C _ ((2 : ℝ)^j), mul_right_comm C D ((2 : ℝ)^j),
    mul_div_mul_left _ _ (mul_ne_zero hp (by positivity)), div_div_eq_mul_div]

end OpenProblems.QEDE060.OrientedMarked
