import Solutions.QEDE060.BalancedConditioning
import Solutions.QEDE060.RainbowPairingCount
import Solutions.QEDE060.LoopMoment

/-!
# The exact unconditioned first moment of balanced rainbow colourings

A labelling inside each colour class transports the compatible pairings to
one fixed colour partition. The same relabellings count the balanced colour
assignments on the original vertices.
-/

namespace OpenProblems.QEDE060

open scoped Nat
open Polynomial

namespace BalancedFirstMoment

abbrev Vertices (m : ℕ) := Fin (6*m)
abbrev Label (m : ℕ) := Vertices m ≃ Fin 3 × Fin (2*m)
abbrev Fibre {m : ℕ} (c : Vertices m → Fin 3) (j : Fin 3) := {v // c v = j}

abbrev Colouring (m : ℕ) :=
  {c : Vertices m → Fin 3 // ∀ j, {v | c v = j}.ncard = 2*m}

private def fibreLabel {m : ℕ} (e : Label m) (j : Fin 3) :
    Fibre (fun v => (e v).1) j ≃ Fin (2*m) where
  toFun v := (e v.val).2
  invFun v := ⟨e.symm (j,v), by simp⟩
  left_inv v := by
    apply Subtype.ext
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext v.property.symm rfl
  right_inv v := by simp

private def colouringOf {m : ℕ} (e : Label m) : Colouring m :=
  ⟨fun v => (e v).1, fun j => by
    rw [← Nat.card_coe_set_eq]
    change Nat.card (Fibre (fun v => (e v).1) j) = 2*m
    rw [Nat.card_congr (fibreLabel e j), Nat.card_fin]⟩

private def combine {m : ℕ} (c : Vertices m → Fin 3)
    (e : ∀ j, Fibre c j ≃ Fin (2*m)) : Label m :=
  (Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaEquivProdOfEquiv e)

private theorem combine_snd {m : ℕ} (c : Vertices m → Fin 3)
    (e : ∀ j, Fibre c j ≃ Fin (2*m)) {j : Fin 3} (v : Fibre c j) :
    (combine c e v.val).2 = e j v := by
  rcases v with ⟨v,hv⟩
  subst j
  rfl

private noncomputable def labelsEquiv (m : ℕ) :
    (Σ c : Colouring m, ∀ j, Fibre c.val j ≃ Fin (2*m)) ≃ Label m :=
  Equiv.ofBijective (fun z => combine z.1.val z.2) (by
    constructor
    · rintro ⟨c,e⟩ ⟨c',e'⟩ h
      have hc : c = c' := Subtype.ext (funext fun v => congrArg (fun l : Label m => (l v).1) h)
      subst c'
      have he : e = e' := by
        funext j
        apply Equiv.ext
        intro v
        rw [← combine_snd c.val e v, ← combine_snd c.val e' v]
        exact congrArg (fun l : Label m => (l v.val).2) h
      subst e'
      rfl
    · intro l
      refine ⟨⟨colouringOf l, fibreLabel l⟩, ?_⟩
      apply Equiv.ext
      intro v
      rfl)

private theorem fibre_card {m : ℕ} (c : Colouring m) (j : Fin 3) :
    Nat.card (Fibre c.val j) = 2*m := by
  rw [show Nat.card (Fibre c.val j) = {v | c.val v = j}.ncard from Nat.card_coe_set_eq _]
  exact c.property j

private noncomputable def chooseLabels {m : ℕ} (c : Colouring m) (j : Fin 3) :
    Fibre c.val j ≃ Fin (2*m) := by
  classical
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, fibre_card, Fintype.card_fin]

/-- Every balanced colour assignment occurs with the same labelling multiplicity. -/
theorem card_colouring_mul (m : ℕ) :
    Nat.card (Colouring m) * ((2*m)!)^3 = (6*m)! := by
  classical
  have hcard : ∀ c : Colouring m, Nat.card (∀ j, Fibre c.val j ≃ Fin (2*m)) = ((2*m)!)^3 := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    have h (j : Fin 3) : Fintype.card (Fibre c.val j ≃ Fin (2*m)) = (2*m)! := by
      rw [Fintype.card_equiv (chooseLabels c j), ← Nat.card_eq_fintype_card, fibre_card]
    simp_rw [h]
    simp
  have heq : Fintype.card (Vertices m) = Fintype.card (Fin 3 × Fin (2*m)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hlabel : Nat.card (Label m) = (6*m)! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq heq), Fintype.card_fin]
  have hsum : Nat.card (Σ c : Colouring m, ∀ j, Fibre c.val j ≃ Fin (2*m)) =
      Nat.card (Colouring m) * ((2*m)!)^3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hcard]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hsum, Nat.card_congr (labelsEquiv m), hlabel]

/-- The multinomial number of balanced assignments of three labelled colours. -/
theorem card_colouring (m : ℕ) : Nat.card (Colouring m) = (6*m)! / ((2*m)!)^3 :=
  (Nat.div_eq_of_eq_mul_left (by positivity) (card_colouring_mul m).symm).symm

private def transportPairing {α β : Type*} (e : α ≃ β) (p : PerfectPairing α) : PerfectPairing β :=
  PerfectPairing.ofInvolutive (fun x => e (p.val (e.symm x)))
    (by intro x; simp only [Equiv.symm_apply_apply, p.involutive (e.symm x), Equiv.apply_symm_apply])
    (fun x h => p.property.2 (e.symm x) (e.injective (h.trans (e.apply_symm_apply x).symm)))

private def pairingRelabel {α β : Type*} (e : α ≃ β) : PerfectPairing α ≃ PerfectPairing β where
  toFun := transportPairing e
  invFun := transportPairing e.symm
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e.symm (e (p.val (e.symm (e x)))) = p.val x
    simp
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e (e.symm (p.val (e (e.symm x)))) = p.val x
    simp

/-- Transport a half-edge with its slot label unchanged. -/
def labelHalfEdge {m : ℕ} (e : Label m) : (Vertices m × Fin 5) ≃ Rainbow.HalfEdge m :=
  (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- Relabel the vertices of each colour class while retaining all five slot labels. -/
def canonPairing {m : ℕ} (e : Label m) : Pairing (6*m) ≃ PerfectPairing (Rainbow.HalfEdge m) :=
  (Pairing.equivPerfect (6*m)).trans (pairingRelabel (labelHalfEdge e))

theorem canon_apply {m : ℕ} (e : Label m) (p : Pairing (6*m)) (v : Vertices m) (s : Fin 5) :
    (canonPairing e p).val ((e v).1,(e v).2,s) = labelHalfEdge e (p.partner (v,s)) := by
  change (labelHalfEdge e) (p.partner ((labelHalfEdge e).symm (labelHalfEdge e (v,s)))) = _
  rw [Equiv.symm_apply_apply]

private theorem canon_partner {m : ℕ} (e : Label m) (p : Pairing (6*m)) (v : Vertices m) (s : Fin 5) :
    ((canonPairing e p).val ((e v).1,(e v).2,s)).1 = (e (p.partner (v,s)).1).1 := by
  have h : ((e v).1,(e v).2,s) = labelHalfEdge e (v,s) := rfl
  rw [h]
  change ((labelHalfEdge e) (p.partner ((labelHalfEdge e).symm (labelHalfEdge e (v,s))))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem property_iff_canon {m : ℕ} (e : Label m) (p : Pairing (6*m)) :
    p.LocallyRainbow (fun v => (e v).1) ↔ Rainbow.LocallyRainbow (canonPairing e p) := by
  rw [Rainbow.locallyRainbow_iff_proper_all]
  constructor
  · intro ⟨hp,hr⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨j,v,s⟩
      let u := e.symm (j,v)
      have hu : e u = (j,v) := e.apply_symm_apply _
      have h := canon_partner e p u s
      rw [hu] at h
      simpa only [hu,h] using hp (u,s)
    · intro j v k hk
      let u := e.symm (j,v)
      have hu : e u = (j,v) := e.apply_symm_apply _
      obtain ⟨s,hs⟩ := hr u k (by simpa only [hu] using hk)
      have h := canon_partner e p u s
      rw [hu] at h
      exact ⟨s,h.trans hs⟩
  · intro ⟨hp,hr⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨v,s⟩
      simpa only [canon_partner] using hp ((e v).1,(e v).2,s)
    · intro v j hj
      obtain ⟨s,hs⟩ := hr (e v).1 (e v).2 j hj
      exact ⟨s,(canon_partner e p v s).symm.trans hs⟩

/-- Choose labels in each fibre of a balanced colouring. -/
theorem exists_label_of_colouring {m : ℕ} (c : Colouring m) :
    ∃ e : Label m, ∀ v, (e v).1 = c.val v :=
  ⟨combine c.val (chooseLabels c),fun _ => rfl⟩

/-- Fixed-colour pairing counts are independent of the labelling of the vertex classes. -/
theorem ncard_pairings (m : ℕ) (c : Colouring m) :
    {p : Pairing (6*m) | p.LocallyRainbow c.val}.ncard =
      (Nat.card (Rainbow.BalancedClass m))^3 * ((5*m)!)^3 := by
  let e := combine c.val (chooseLabels c)
  have he (v : Vertices m) : (e v).1 = c.val v := rfl
  let ep := (canonPairing e).subtypeEquiv (fun p => by
    simpa only [he] using property_iff_canon e p)
  have h := Nat.card_congr ep
  change Nat.card ↑{p : Pairing (6*m) | p.LocallyRainbow c.val} =
    Nat.card ↑{p : PerfectPairing (Rainbow.HalfEdge m) | Rainbow.LocallyRainbow p} at h
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Rainbow.ncard_locallyRainbow] at h
  exact h

private def rainbowColouringEquiv {m : ℕ} (p : Pairing (6*m)) :
    p.balancedRainbowColourings ≃ {c : Colouring m // p.LocallyRainbow c.val} where
  toFun c := ⟨⟨c.val,c.property.2⟩,c.property.1⟩
  invFun c := ⟨c.val.val,c.property,c.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ncard_rainbowColourings {m : ℕ} (p : Pairing (6*m)) :
    p.balancedRainbowColourings.ncard = {c : Colouring m | p.LocallyRainbow c.val}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (rainbowColouringEquiv p)

/-- Exact finite expectation before the saddle-point estimate in Lemma 3.1. -/
theorem mean_count (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ)) =
      (((6*m)! / ((2*m)!)^3 : ℕ) : ℝ) *
        ((Nat.card (Rainbow.BalancedClass m) : ℝ)^3 * (((5*m)! : ℝ)^3)) /
        (((30*m)! / (2^(15*m) * (15*m)!) : ℕ) : ℝ) := by
  classical
  change (∑ p : Pairing (6*m), (Fintype.card (Pairing (6*m)) : ℝ)⁻¹ *
    (p.balancedRainbowColourings.ncard : ℝ)) = _
  simp_rw [← Finset.mul_sum, ncard_rainbowColourings]
  have hswap : (∑ p : Pairing (6*m), ({c : Colouring m | p.LocallyRainbow c.val}.ncard : ℝ)) =
      ∑ c : Colouring m, ({p : Pairing (6*m) | p.LocallyRainbow c.val}.ncard : ℝ) :=
    Pairing.sum_ncard_comm (fun (p : Pairing (6*m)) (c : Colouring m) => p.LocallyRainbow c.val)
  rw [hswap]
  simp_rw [ncard_pairings, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card (α := Colouring m), card_colouring]
  have h : Fintype.card (Pairing (6*m)) = (30*m)! / (2^(15*m) * (15*m)!) := by
    simpa only [← mul_assoc, show 2*3=6 by decide, show 10*3=30 by decide, show 5*3=15 by decide]
      using Pairing.card_even (3*m)
  rw [h, div_eq_mul_inv]
  ring

/-- The exact identity preceding the saddle-point estimate in Díaz et al., Lemma 3.1. -/
theorem mean_count_coefficient (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ)) =
      (((6*m)! / ((2*m)!)^3 : ℕ) : ℝ) *
        (((((((X : ℤ[X]) + 1)^5 - X^5 - 1) ^ (2*m)).coeff (5*m) : ℤ) : ℝ)^3 *
          (((5*m)! : ℝ)^3)) /
        (((30*m)! / (2^(15*m) * (15*m)!) : ℕ) : ℝ) := by
  have h := rainbow_class_coefficient m
  rw [← Nat.card_coe_set_eq] at h
  change ((((X : ℤ[X]) + 1)^5 - X^5 - 1) ^ (2*m)).coeff (5*m) =
    (Nat.card (Rainbow.BalancedClass m) : ℤ) at h
  rw [mean_count, h, Int.cast_natCast]

open Classical in
private theorem sum_weighted (m : ℕ) (f : Pairing (6*m) → ℝ)
    (g : PerfectPairing (Rainbow.HalfEdge m) → ℝ) (hfg : ∀ e p, f p = g (canonPairing e p)) :
    (∑ p : Pairing (6*m), (p.balancedRainbowColourings.ncard : ℝ) * f p) =
      (Nat.card (Colouring m) : ℝ) *
        ∑ q : {p : PerfectPairing (Rainbow.HalfEdge m) // Rainbow.LocallyRainbow p}, g q.val := by
  classical
  let e : (Σ p : Pairing (6*m), {c : Colouring m // p.LocallyRainbow c.val}) ≃
      (Σ c : Colouring m, {p : Pairing (6*m) // p.LocallyRainbow c.val}) :=
    ⟨fun z => ⟨z.2.val,⟨z.1,z.2.property⟩⟩,fun z => ⟨z.2.val,⟨z.1,z.2.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  let eColour (c : Colouring m) : {p : Pairing (6*m) // p.LocallyRainbow c.val} ≃
      {p : PerfectPairing (Rainbow.HalfEdge m) // Rainbow.LocallyRainbow p} :=
    (canonPairing (combine c.val (chooseLabels c))).subtypeEquiv (fun p =>
      property_iff_canon (combine c.val (chooseLabels c)) p)
  calc
    _ = ∑ p : Pairing (6*m), ∑ _c : {c : Colouring m // p.LocallyRainbow c.val}, f p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,
        ← Nat.card_coe_set_eq p.balancedRainbowColourings,Nat.card_congr (rainbowColouringEquiv p)]
    _ = ∑ c : Colouring m, ∑ p : {p : Pairing (6*m) // p.LocallyRainbow c.val}, f p.val := by
      rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ _c : Colouring m, ∑ q : {p : PerfectPairing (Rainbow.HalfEdge m) // Rainbow.LocallyRainbow p},
        g q.val := by
      apply Finset.sum_congr rfl
      intro c _
      exact Fintype.sum_equiv (eColour c) _ _ fun p => hfg _ p.val
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]

open Classical in
/-- A statistic invariant under vertex relabelling has the fixed-colour law under rainbow tilting. -/
theorem tilted_mean_eq_canonical (m : ℕ) (f : Pairing (6*m) → ℝ)
    (g : PerfectPairing (Rainbow.HalfEdge m) → ℝ) (hfg : ∀ e p, f p = g (canonPairing e p)) :
    (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p * f p) =
      (∑ q : {p : PerfectPairing (Rainbow.HalfEdge m) // Rainbow.LocallyRainbow p}, g q.val) /
        ({p : PerfectPairing (Rainbow.HalfEdge m) | Rainbow.LocallyRainbow p}.ncard : ℝ) := by
  classical
  have hC : (Nat.card (Colouring m) : ℝ) ≠ 0 := by
    exact_mod_cast (show Nat.card (Colouring m) ≠ 0 from fun h => by
      have h' := card_colouring_mul m
      rw [h,zero_mul] at h'
      exact (Nat.factorial_ne_zero _ h'.symm))
  have hP : (Fintype.card (Pairing (6*m)) : ℝ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt (by
      have hHalf : Fintype.card (Fin (6*m) × Fin 5) = 2*(15*m) := by
        simp only [Fintype.card_prod,Fintype.card_fin]
        omega
      rw [← Nat.card_eq_fintype_card,Nat.card_congr (Pairing.equivPerfect (6*m)),
        PerfectPairing.card_eq_prod_odd hHalf]
      exact Finset.prod_pos fun i _ => by omega)))
  let a := (Fintype.card (Pairing (6*m)) : ℝ)⁻¹
  unfold Pairing.normalizedRainbow
  change (∑ p : Pairing (6*m), a * ((p.balancedRainbowColourings.ncard : ℝ) /
    (∑ p : Pairing (6*m), a * (p.balancedRainbowColourings.ncard : ℝ)) * f p)) = _
  have hsum := sum_weighted m (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at hsum
  have ha : (∑ p : Pairing (6*m), a * (p.balancedRainbowColourings.ncard : ℝ)) =
      a * ∑ p : Pairing (6*m), (p.balancedRainbowColourings.ncard : ℝ) :=
    (Finset.mul_sum ..).symm
  rw [ha]
  calc
    _ = (∑ p : Pairing (6*m), a * ((p.balancedRainbowColourings.ncard : ℝ) * f p)) /
        (a * ∑ p : Pairing (6*m), (p.balancedRainbowColourings.ncard : ℝ)) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [← Finset.mul_sum,mul_div_mul_left _ _ hP,sum_weighted m f g hfg,hsum,
        mul_div_mul_left _ _ hC]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,← Nat.card_eq_fintype_card]
      rw [← Nat.card_coe_set_eq {p : PerfectPairing (Rainbow.HalfEdge m) | Rainbow.LocallyRainbow p}]
      rfl

end BalancedFirstMoment

end OpenProblems.QEDE060
