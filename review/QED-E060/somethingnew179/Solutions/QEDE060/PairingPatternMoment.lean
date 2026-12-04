import Solutions.QEDE060.CycleWitness

/-!
# Finite incidence patterns in a random pairing

A pattern fixes the half-edges of its edges before labelling its
vertices. Patterns with more edges than vertices have vanishing
expected numbers of injective realizations.
-/

namespace OpenProblems.QEDE060.PairingPattern

variable {v e n : ℕ}

/-- The slots in each fixed edge are indexed by false and true. -/
abbrev Pattern (v e : ℕ) := Fin e × Bool ↪ Fin v × Fin 5

/-- Replace each local vertex index by its global label. -/
def transport (u : Fin v ↪ Fin n) : Fin v × Fin 5 ↪ Fin n × Fin 5 :=
  ⟨fun x => (u x.1,x.2), fun _ _ h => Prod.ext (u.injective (congrArg Prod.fst h))
    (congrArg (fun z : Fin n × Fin 5 => z.2) h)⟩

def Realizes (shape : Pattern v e) (p : Pairing n) (u : Fin v ↪ Fin n) : Prop :=
  ∀ j, p.partner (transport u (shape (j,false))) = transport u (shape (j,true))

noncomputable def count (shape : Pattern v e) (p : Pairing n) : ℕ :=
  {u : Fin v ↪ Fin n | Realizes shape p u}.ncard

noncomputable def mean (shape : Pattern v e) (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (count shape p : ℝ)) / Fintype.card (Pairing n)

/-- Exact expected number of injective realizations of one incidence pattern. -/
theorem mean_even (shape : Pattern v e) (m : ℕ) (he : e ≤ 5*m) :
    mean shape (2*m) =
      ((2*m : ℕ).descFactorial v : ℝ) /
        ∏ i ∈ Finset.range e, (2 * ((5*m-e : ℕ) + i) + 1 : ℝ) := by
  classical
  unfold mean count
  rw [Pairing.sum_ncard_comm (fun (p : Pairing (2*m)) u => Realizes shape p u),
    div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  change (∑ u : Fin v ↪ Fin (2*m), pairingFraction {p | Realizes shape p u}) = _
  have h (u : Fin v ↪ Fin (2*m)) : pairingFraction {p | Realizes shape p u} =
      (∏ i ∈ Finset.range e, (2 * ((5*m-e : ℕ) + i) + 1 : ℝ))⁻¹ :=
    Pairing.fraction_prescribed m e (shape.trans (transport u)) he
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, div_eq_mul_inv]

open Filter Topology

/-- A fixed pattern with more edges than vertices has a vanishing mean. -/
theorem tendsto_mean_even_of_more_edges (shape : Pattern v e) (hv : v < e) :
    Tendsto (fun m : ℕ => mean shape (2*m)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ)^v * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ)^v)).mul hinv
  apply squeeze_zero' _ _ hlim
  · exact .of_forall fun m => div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (e+1)] with m hm
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm₀ : (0 : ℝ) < m := by linarith
    have hdpos : 0 < (m : ℝ)^e := pow_pos hm₀ _
    have hnum : ((2*m : ℕ).descFactorial v : ℝ) ≤ (2*(m : ℝ))^v := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        show (2*(m : ℝ))^v = ∏ _i ∈ Finset.range v, (2*(m : ℝ)) by simp]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro i _
      exact_mod_cast Nat.sub_le (2*m) i
    have hden : (m : ℝ)^e ≤ ∏ i ∈ Finset.range e, (2 * ((5*m-e : ℕ) + i) + 1 : ℝ) := by
      rw [show (m : ℝ)^e = ∏ _i ∈ Finset.range e, (m : ℝ) by simp]
      apply Finset.prod_le_prod (fun _ _ => hm₀.le)
      intro i _
      rw [Nat.cast_sub (by omega : e ≤ 5*m), Nat.cast_mul, Nat.cast_ofNat]
      have he : (e : ℝ) ≤ m := by exact_mod_cast (show e ≤ m by omega)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [mean_even shape m (by omega)]
    calc
      _ ≤ (2*(m : ℝ))^v / (m : ℝ)^e :=
        div_le_div₀ (by positivity) hnum hdpos hden
      _ ≤ (2*(m : ℝ))^v / ((m : ℝ)^v * m) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [← pow_succ]
        exact pow_le_pow_right₀ hm₁ hv
      _ = (2 : ℝ)^v * (m : ℝ)⁻¹ := by
        rw [mul_pow]
        field_simp [hm₀.ne']

end OpenProblems.QEDE060.PairingPattern
