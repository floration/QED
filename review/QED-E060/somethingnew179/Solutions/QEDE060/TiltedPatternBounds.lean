import Solutions.QEDE060.MarkedRainbowPairings
import Solutions.QEDE060.BalancedFirstMoment
import Solutions.QEDE060.PairingPatternMoment

/-!
# Uniform incidence-pattern estimates under rainbow tilting

With the colours fixed, a prescribed pair removes one position from an
opposite-colour matching. A pattern with `e` edges therefore has probability
at most `m⁻ᵉ` under the tilted law on `6*m` vertices, for `e ≤ m`.
-/

open Finset
open scoped Nat

namespace OpenProblems.QEDE060

namespace Rainbow

private theorem card_forcedClass_le {m : ℕ} {s : Set (HalfEdge m)} (p : PerfectPairing s) (c : Fin 3) :
    Nat.card (ForcedClass p c) ≤ Nat.card (BalancedClass m) := by
  let f (a : ForcedClass p c) : BalancedClass m :=
    ⟨fun v => ⟨(a.val v).val, (Finset.mem_filter.mp (a.val v).property).1⟩, a.property⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  funext v
  exact Subtype.ext (congrArg (fun z : BalancedClass m => (z.val v).val) h)

private theorem pow_mul_factorial_le {m k : ℕ} (hk : k ≤ m) :
    (5*m-k)! * m^k ≤ (5*m)! := by
  have hpow : m^k ≤ (5*m).descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, show m^k = ∏ _i ∈ range k, m by simp]
    exact prod_le_prod' fun i hi => by have hi := mem_range.mp hi; omega
  exact (Nat.mul_le_mul_left _ hpow).trans_eq (Nat.factorial_mul_descFactorial (by omega))

private theorem card_prescribedRainbow_mul_pow_le {m e : ℕ} {s : Set (HalfEdge m)}
    (p : PerfectPairing s) (hs : Nat.card s = 2*e) (he : e ≤ m) :
    Nat.card (PrescribedRainbow p) * m^e ≤ {q : PerfectPairing (HalfEdge m) | LocallyRainbow q}.ncard := by
  classical
  by_cases hp : ProperPrescribed p
  · have hsum : ∑ c, usedBucket p c = e := by have h := twice_sum_usedBucket p hp; omega
    have hb (c : Fin 3) : usedBucket p c ≤ m :=
      (single_le_sum (f := usedBucket p) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (hsum.symm ▸ he)
    have hpw : m^e = ∏ c, m^(usedBucket p c) := by rw [prod_pow_eq_pow_sum, hsum]
    rw [card_prescribedRainbow p hp, ncard_locallyRainbow, mul_assoc, hpw, ← prod_mul_distrib]
    have h₁ : ∏ c, Nat.card (ForcedClass p c) ≤ (Nat.card (BalancedClass m))^3 := by
      rw [show (Nat.card (BalancedClass m))^3 = ∏ _c : Fin 3, Nat.card (BalancedClass m) by
        rw [prod_const, card_univ, Fintype.card_fin]]
      exact prod_le_prod' fun c _ => card_forcedClass_le p c
    have h₂ : (∏ c, (5*m-usedBucket p c)! * m^(usedBucket p c)) ≤ ((5*m)!)^3 := by
      rw [show ((5*m)!)^3 = ∏ _c : Fin 3, (5*m)! by rw [prod_const, card_univ, Fintype.card_fin]]
      exact prod_le_prod' fun c _ => pow_mul_factorial_le (hb c)
    exact Nat.mul_le_mul h₁ h₂
  · have hemp : IsEmpty (PrescribedRainbow p) := ⟨fun q => hp (fun x => by
      have h := (locallyRainbow_iff_proper_all q.val).mp q.property.1 |>.1 x.val
      rw [q.property.2 x] at h
      exact h.symm)⟩
    let := hemp
    rw [Nat.card_of_isEmpty, zero_mul]
    exact Nat.zero_le _

/-- The uniform bound for an injectively labelled pattern in the fixed-colour model. -/
theorem card_contains_mul_pow_le {m e : ℕ} (a : Fin e × Bool ↪ HalfEdge m) (he : e ≤ m) :
    Nat.card {q : PerfectPairing (HalfEdge m) // LocallyRainbow q ∧ ∀ j, q.val (a (j,false)) = a (j,true)} * m^e ≤
      {q : PerfectPairing (HalfEdge m) | LocallyRainbow q}.ncard := by
  have hs : Nat.card (Set.range a) = 2*e := by
    rw [← Nat.card_congr (Equiv.ofInjective a a.injective), Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]
  rw [← Nat.card_congr (Equiv.subtypeEquivRight fun q => and_congr_right (fun _ => PerfectPairing.prescribed_iff a q))]
  exact card_prescribedRainbow_mul_pow_le (PerfectPairing.prescribed a) hs he

end Rainbow

open BalancedFirstMoment

private theorem card_contains_for_colour_mul_pow_le {m e : ℕ} (a : Fin e × Bool ↪ Fin (6*m) × Fin 5)
    (he : e ≤ m) (c : Colouring m) :
    {p : Pairing (6*m) | p.LocallyRainbow c.val ∧ ∀ j, p.partner (a (j,false)) = a (j,true)}.ncard * m^e ≤
      {p : Pairing (6*m) | p.LocallyRainbow c.val}.ncard := by
  obtain ⟨l, hl⟩ := exists_label_of_colouring c
  let E : (Fin (6*m) × Fin 5) ≃ Rainbow.HalfEdge m :=
    (l.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let b := a.trans E.toEmbedding
  have h (p : Pairing (6*m)) (x : Fin (6*m) × Fin 5) :
      (canonPairing l p).val (E x) = E (p.partner x) := canon_apply l p x.1 x.2
  let eqv := (canonPairing l).subtypeEquiv (p := fun p => p.LocallyRainbow c.val ∧
    ∀ j, p.partner (a (j,false)) = a (j,true)) (q := fun q => Rainbow.LocallyRainbow q ∧
    ∀ j, q.val (b (j,false)) = b (j,true)) (fun p => by
      refine and_congr ?_ ?_
      · simpa only [hl] using property_iff_canon l p
      · constructor
        · intro hp j
          change (canonPairing l p).val (E (a (j,false))) = E (a (j,true))
          rw [h, hp]
        · intro hp j
          apply E.injective
          rw [← h]
          exact hp j)
  rw [← Nat.card_coe_set_eq]
  change Nat.card {p : Pairing (6*m) // p.LocallyRainbow c.val ∧ ∀ j, p.partner (a (j,false)) = a (j,true)} * m^e ≤ _
  rw [Nat.card_congr eqv, ncard_pairings, ← Rainbow.ncard_locallyRainbow]
  exact Rainbow.card_contains_mul_pow_le b he

private theorem sum_contains_mul_pow_le {m e : ℕ} (a : Fin e × Bool ↪ Fin (6*m) × Fin 5) (he : e ≤ m) :
    (∑ p : Pairing (6*m), (if ∀ j, p.partner (a (j,false)) = a (j,true) then
      p.balancedRainbowColourings.ncard else 0)) * m^e ≤
      ∑ p : Pairing (6*m), p.balancedRainbowColourings.ncard := by
  classical
  let P (p : Pairing (6*m)) := ∀ j, p.partner (a (j,false)) = a (j,true)
  have heq (p : Pairing (6*m)) : (if P p then p.balancedRainbowColourings.ncard else 0) =
      {c : Colouring m | p.LocallyRainbow c.val ∧ P p}.ncard := by
    by_cases h : P p <;> simp [h, ncard_rainbowColourings]
  change (∑ p : Pairing (6*m), (if P p then p.balancedRainbowColourings.ncard else 0)) * m^e ≤ _
  have hr : (∑ p : Pairing (6*m), ((if P p then p.balancedRainbowColourings.ncard else 0 : ℕ) : ℝ)) * (m : ℝ)^e ≤
      ∑ p : Pairing (6*m), (p.balancedRainbowColourings.ncard : ℝ) := by
    simp_rw [heq, ncard_rainbowColourings]
    rw [Pairing.sum_ncard_comm (fun (p : Pairing (6*m)) (c : Colouring m) => p.LocallyRainbow c.val ∧ P p),
      Pairing.sum_ncard_comm (fun (p : Pairing (6*m)) (c : Colouring m) => p.LocallyRainbow c.val), sum_mul]
    exact sum_le_sum fun c _ => by exact_mod_cast card_contains_for_colour_mul_pow_le a he c
  exact_mod_cast hr

/-- The probability of any fixed set of `e` disjoint pairs under normalized
rainbow tilting is at most `1/m^e`, uniformly in its half-edge labels. -/
theorem tilted_on_prescribed_le {m e : ℕ} (hm : 0 < m) (a : Fin e × Bool ↪ Fin (6*m) × Fin 5) (he : e ≤ m) :
    (Pairing.experimentMulSix m).on (fun p => ∀ j, p.partner (a (j,false)) = a (j,true))
      (Pairing.normalizedRainbow m) ≤ ((m : ℝ)^e)⁻¹ := by
  classical
  let P (p : Pairing (6*m)) := ∀ j, p.partner (a (j,false)) = a (j,true)
  letI : DecidablePred P := fun p => Classical.propDecidable (P p)
  let w (p : Pairing (6*m)) := (p.balancedRainbowColourings.ncard : ℝ)
  let E := Pairing.experimentMulSix m
  let M := (m : ℝ)^e
  let A := ∑ p : Pairing (6*m), if P p then w p else 0
  let B := ∑ p : Pairing (6*m), w p
  let z := (Fintype.card (Pairing (6*m)) : ℝ)⁻¹
  have hM : 0 < M := by positivity
  have hz : 0 ≤ z := by positivity
  have hB : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hA : A * M ≤ B := by
    dsimp [A, M, B, w]
    have hsum : (∑ p : Pairing (6*m), (if P p then p.balancedRainbowColourings.ncard else 0)) =
        ∑ p : Pairing (6*m), @ite ℕ (P p)
          (Nat.decidableForallFin (fun j => p.partner (a (j,false)) = a (j,true))) p.balancedRainbowColourings.ncard 0 := by
      apply sum_congr rfl
      intro p _
      split_ifs <;> rfl
    have h := sum_contains_mul_pow_le a he
    rw [← hsum] at h
    exact_mod_cast h
  have hEq : E.on P (Pairing.normalizedRainbow m) = z * A / (z * B) := by
    unfold FiniteExperiment.on Pairing.normalizedRainbow FiniteExperiment.mean
    dsimp only [E, Pairing.experimentMulSix, FiniteExperiment.uniform]
    change (∑ p : Pairing (6*m), z * (if P p then w p / (∑ q : Pairing (6*m), z * w q) else 0)) = _
    have hden : (∑ q : Pairing (6*m), z * w q) = z * B := (mul_sum ..).symm
    rw [hden, ← mul_sum]
    have hs : (∑ p : Pairing (6*m), if P p then w p / (z * B) else 0) = A / (z * B) := by
      unfold A
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [hs, mul_div_assoc]
  change E.on P (Pairing.normalizedRainbow m) ≤ M⁻¹
  rw [hEq]
  have h : (z * A / (z * B)) * M ≤ 1 := by
    rw [div_mul_eq_mul_div, mul_assoc]
    have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hz) (mul_nonneg hz hB)
    apply hb.trans
    by_cases h : z * B = 0
    · simp [h]
    · rw [div_self h]
  apply (le_div_iff₀ hM).mpr at h
  simpa only [one_div] using h

open Filter
open scoped Topology

namespace PairingPattern

noncomputable def tiltedMean {v e : ℕ} (shape : Pattern v e) (m : ℕ) : ℝ :=
  (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p * (count shape p : ℝ))

open Classical in
private theorem tiltedMean_eq_sum {v e : ℕ} (shape : Pattern v e) (m : ℕ) :
    tiltedMean shape m = ∑ u : Fin v ↪ Fin (6*m), (Pairing.experimentMulSix m).on
      (fun p => Realizes shape p u) (Pairing.normalizedRainbow m) := by
  let w (p : Pairing (6*m)) := Pairing.normalizedRainbow m p
  let z := (Fintype.card (Pairing (6*m)) : ℝ)⁻¹
  have hcount (p : Pairing (6*m)) : (count shape p : ℝ) =
      ∑ u : Fin v ↪ Fin (6*m), if Realizes shape p u then (1 : ℝ) else 0 := by
    classical
    unfold count
    have he : ({u : Fin v ↪ Fin (6*m) | Realizes shape p u}).toFinset =
        univ.filter (fun u => Realizes shape p u) := by ext; simp
    rw [Set.ncard_eq_toFinset_card', he, Finset.card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    split_ifs <;> norm_num
  unfold tiltedMean FiniteExperiment.on FiniteExperiment.mean
  dsimp only [Pairing.experimentMulSix, FiniteExperiment.uniform]
  change ∑ p : Pairing (6*m), z * (w p * (count shape p : ℝ)) =
    ∑ u : Fin v ↪ Fin (6*m), ∑ p : Pairing (6*m), z * (if Realizes shape p u then w p else 0)
  simp_rw [hcount, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

private theorem tiltedMean_nonneg {v e : ℕ} (shape : Pattern v e) (m : ℕ) : 0 ≤ tiltedMean shape m := by
  unfold tiltedMean Pairing.normalizedRainbow FiniteExperiment.mean
  apply sum_nonneg
  intro p _
  exact mul_nonneg ((Pairing.experimentMulSix m).mass_nonneg p) (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun q _ => mul_nonneg
      ((Pairing.experimentMulSix m).mass_nonneg q) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))

/-- Every dense pattern has vanishing expectation under rainbow tilting. -/
theorem tendsto_tiltedMean_of_more_edges {v e : ℕ} (shape : Pattern v e) (hv : v < e) :
    Tendsto (tiltedMean shape) atTop (𝓝 0) := by
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat ((6 : ℝ)^v))
  apply squeeze_zero' (.of_forall fun m => tiltedMean_nonneg shape m) _ hlim
  filter_upwards [eventually_ge_atTop (e+1)] with m hm
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have he : e ≤ m := by omega
  rw [tiltedMean_eq_sum]
  calc
    _ ≤ ∑ _u : Fin v ↪ Fin (6*m), ((m : ℝ)^e)⁻¹ := sum_le_sum fun u _ =>
      tilted_on_prescribed_le (by omega) (shape.trans (transport u)) he
    _ = ((6*m : ℕ).descFactorial v : ℝ) / (m : ℝ)^e := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin, div_eq_mul_inv]
    _ ≤ (6 * (m : ℝ))^v / (m : ℝ)^e := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        show (6 * (m : ℝ))^v = ∏ _i ∈ range v, (6*(m : ℝ)) by simp]
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      exact_mod_cast Nat.sub_le (6*m) i
    _ ≤ (6 * (m : ℝ))^v / ((m : ℝ)^v * m) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← pow_succ]
      exact pow_le_pow_right₀ hm₁ hv
    _ = (6 : ℝ)^v / (m : ℝ) := by rw [mul_pow]; field_simp

end PairingPattern

end OpenProblems.QEDE060
