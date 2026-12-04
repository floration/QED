import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Solutions.QEDE060.LoopMoment

/-!
# Rooted, oriented cycle witnesses in the configuration model

A permutation of abstract vertex positions describes an ordered family
of disjoint cycles. An injective labelling chooses the graph vertices.
At each position there are twenty choices of the two ordered half-edges.
-/

namespace OpenProblems.QEDE060.CycleWitness

/-- Injectively labelled vertex positions, with two distinct slots at each vertex. -/
abbrev Label (ι : Type*) (n : ℕ) := (ι ↪ Fin n) × (ι → Bool ↪ Fin 5)

variable {ι : Type*} {n : ℕ}

/-- The outgoing or incoming half-edge at a labelled position. -/
def stub (a : Label ι n) (i : ι) (outOrIn : Bool) : Fin n × Fin 5 :=
  (a.1 i, a.2 i outOrIn)

def Realizes (σ : Equiv.Perm ι) (p : Pairing n) (a : Label ι n) : Prop :=
  ∀ i, p.partner (stub a i false) = stub a (σ i) true

private def allStubs (a : Label ι n) : ι × Bool ↪ Fin n × Fin 5 :=
  ⟨fun x => stub a x.1 x.2, by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hij : i = j := a.1.injective (congrArg Prod.fst h)
    subst j
    exact Prod.ext rfl ((a.2 i).injective (congrArg Prod.snd h))⟩

private def permuteIncoming (σ : Equiv.Perm ι) : Equiv.Perm (ι × Bool) where
  toFun x := (if x.2 then σ x.1 else x.1, x.2)
  invFun x := (if x.2 then σ.symm x.1 else x.1, x.2)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

/-- Distinct vertex positions and distinct slots ensure all prescribed pairs are disjoint. -/
def stubEmbedding (σ : Equiv.Perm ι) (a : Label ι n) :
    ι × Bool ↪ Fin n × Fin 5 :=
  (permuteIncoming σ).toEmbedding.trans (allStubs a)

@[simp] theorem stubEmbedding_false (σ : Equiv.Perm ι) (a : Label ι n) (i : ι) :
    stubEmbedding σ a (i,false) = stub a i false := rfl

@[simp] theorem stubEmbedding_true (σ : Equiv.Perm ι) (a : Label ι n) (i : ι) :
    stubEmbedding σ a (i,true) = stub a (σ i) true := rfl

/-- The probability of any fixed injectively labelled family of cycles. -/
theorem fraction_realizes [Fintype ι] (m : ℕ) (σ : Equiv.Perm ι) (a : Label ι (2*m))
    (h : Fintype.card ι ≤ 5*m) :
    pairingFraction {p : Pairing (2*m) | Realizes σ p a} =
      (∏ i ∈ Finset.range (Fintype.card ι), (2 * ((5*m - Fintype.card ι : ℕ) + i) + 1 : ℝ))⁻¹ := by
  let e := (Fintype.equivFin ι).symm
  let f := (e.prodCongr (Equiv.refl Bool)).toEmbedding.trans (stubEmbedding σ a)
  have he : {p : Pairing (2*m) | Realizes σ p a} =
      {p : Pairing (2*m) | ∀ j, p.partner (f (j,false)) = f (j,true)} := by
    ext p
    change (∀ i, p.partner (stub a i false) = stub a (σ i) true) ↔
      (∀ j, p.partner (stub a (e j) false) = stub a (σ (e j)) true)
    exact ⟨fun hp j => hp (e j), fun hp i => by simpa only [Equiv.apply_symm_apply] using hp (e.symm i)⟩
  rw [he, Pairing.fraction_prescribed m (Fintype.card ι) f h]

private theorem slots_card : Fintype.card (Bool ↪ Fin 5) = 20 := by
  rw [Fintype.card_embedding_eq, Fintype.card_bool, Fintype.card_fin]
  decide

theorem card_labels [Fintype ι] (n : ℕ) :
    Nat.card (Label ι n) = n.descFactorial (Fintype.card ι) * 20^(Fintype.card ι) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fun, Fintype.card_fin, slots_card]

/-- Number of realised injective labellings of a cycle shape. -/
noncomputable def rootedCount (σ : Equiv.Perm ι) (p : Pairing n) : ℕ :=
  {a : Label ι n | Realizes σ p a}.ncard

noncomputable def meanRootedCount (σ : Equiv.Perm ι) (n : ℕ) : ℝ :=
  (∑ p : Pairing n, (rootedCount σ p : ℝ)) / Fintype.card (Pairing n)

/-- Exact rooted disjoint-cycle count, before removing root and orientation choices. -/
theorem meanRootedCount_even [Fintype ι] (m : ℕ) (σ : Equiv.Perm ι)
    (h : Fintype.card ι ≤ 5*m) :
    meanRootedCount σ (2*m) =
      ((2*m : ℕ).descFactorial (Fintype.card ι) : ℝ) * 20^(Fintype.card ι) /
        ∏ i ∈ Finset.range (Fintype.card ι), (2 * ((5*m - Fintype.card ι : ℕ) + i) + 1 : ℝ) := by
  classical
  unfold meanRootedCount rootedCount
  rw [Pairing.sum_ncard_comm (fun (p : Pairing (2*m)) a => Realizes σ p a),
    div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  change (∑ a : Label ι (2*m), pairingFraction {p | Realizes σ p a}) = _
  simp_rw [fraction_realizes m σ _ h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, card_labels,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-- The standard single cycle, including loops and double edges. -/
noncomputable abbrev orientedCount (k : ℕ) (p : Pairing n) : ℕ := rootedCount (finRotate k) p

open Filter Topology

private noncomputable def scaledFactor (r i m : ℕ) : ℝ :=
  ((2 - (i : ℝ) / m) * 20) / (10 + (2 * (i : ℝ) - 2 * r + 1) / m)

private theorem tendsto_scaledFactor (r i : ℕ) :
    Tendsto (scaledFactor r i) atTop (𝓝 (4 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hn := ((tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := (i : ℝ))).mul hinv)).mul (tendsto_const_nhds (x := (20 : ℝ)))
  have hd := (tendsto_const_nhds (x := (10 : ℝ))).add
    ((tendsto_const_nhds (x := (2 * (i : ℝ) - 2 * r + 1))).mul hinv)
  have h := hn.div hd (by norm_num)
  change Tendsto (fun m : ℕ => ((2 - (i : ℝ) * (m : ℝ)⁻¹) * 20) /
    (10 + (2 * (i : ℝ) - 2 * r + 1) * (m : ℝ)⁻¹)) atTop
      (𝓝 (((2 - (i : ℝ) * 0) * 20) / (10 + (2 * (i : ℝ) - 2 * r + 1) * 0))) at h
  have he : (((2 - (i : ℝ) * 0) * 20) / (10 + (2 * (i : ℝ) - 2 * r + 1) * 0)) = 4 := by norm_num
  rw [he] at h
  unfold scaledFactor
  simpa only [div_eq_mul_inv] using h

private theorem scaledFactor_eq {r i m : ℕ} (hr : r ≤ m) (hm : 0 < m) (hi : i < r) :
    scaledFactor r i m = ((2*m-i : ℕ) : ℝ) * 20 /
      (2 * ((5*m-r : ℕ) + i) + 1 : ℝ) := by
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn : (2 - (i : ℝ) / m) * 20 = (2 * (m : ℝ) - i) * 20 / m := by
    field_simp
  have hd : 10 + (2 * (i : ℝ) - 2 * r + 1) / m =
      (2 * (5 * (m : ℝ) - r + i) + 1) / m := by
    field_simp
    ring
  rw [scaledFactor, hn, hd, div_div_div_cancel_right₀ hm₀, Nat.cast_sub (by omega : i ≤ 2*m),
    Nat.cast_sub (by omega : r ≤ 5*m)]
  norm_num

/-- Each selected vertex position contributes a factor of four in the limit. -/
theorem tendsto_meanRootedCount_even [Fintype ι] (σ : Equiv.Perm ι) :
    Tendsto (fun m : ℕ => meanRootedCount σ (2*m)) atTop (𝓝 (4 ^ Fintype.card ι : ℝ)) := by
  let r := Fintype.card ι
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range r, scaledFactor r i m) atTop
      (𝓝 (4^r : ℝ)) := by
    simpa using tendsto_finsetProd (Finset.range r) (fun i _ => tendsto_scaledFactor r i)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with m hm
  rw [meanRootedCount_even m σ (by change r ≤ 5*m; omega)]
  change (∏ i ∈ Finset.range r, scaledFactor r i m) = ((2*m : ℕ).descFactorial r : ℝ) * 20^r /
    ∏ i ∈ Finset.range r, (2 * ((5*m-r : ℕ) + i) + 1 : ℝ)
  have h20 : (20 : ℝ)^r = ∏ _i ∈ Finset.range r, (20 : ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, h20, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact scaledFactor_eq (by omega) (by omega) (Finset.mem_range.mp hi)

/-- Each marked cycle rotates only the positions carrying its own index. -/
def familyRotation (length : ι → ℕ) : Equiv.Perm (Σ j, Fin (length j)) :=
  Equiv.sigmaCongrRight fun j => finRotate (length j)

theorem card_family_positions [Fintype ι] (length : ι → ℕ) :
    Fintype.card (Σ j, Fin (length j)) = ∑ j, length j := by
  simp [Fintype.card_sigma]

/-- Exact count for an ordered family, with a distinguished root and orientation on each cycle. -/
theorem meanRootedCount_family_even [Fintype ι] (length : ι → ℕ) (m : ℕ)
    (h : (∑ j, length j) ≤ 5*m) :
    meanRootedCount (familyRotation length) (2*m) =
      ((2*m : ℕ).descFactorial (∑ j, length j) : ℝ) * 20^(∑ j, length j) /
        ∏ i ∈ Finset.range (∑ j, length j), (2 * ((5*m - (∑ j, length j) : ℕ) + i) + 1 : ℝ) := by
  simpa only [card_family_positions] using meanRootedCount_even m (familyRotation length)
    (by simpa only [card_family_positions] using h)

theorem tendsto_meanRootedCount_family_even [Fintype ι] (length : ι → ℕ) :
    Tendsto (fun m : ℕ => meanRootedCount (familyRotation length) (2*m)) atTop
      (𝓝 (4 ^ (∑ j, length j) : ℝ)) := by
  simpa only [card_family_positions] using tendsto_meanRootedCount_even (familyRotation length)

end OpenProblems.QEDE060.CycleWitness
