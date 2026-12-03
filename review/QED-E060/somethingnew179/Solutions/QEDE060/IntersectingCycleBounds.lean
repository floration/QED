import Solutions.QEDE060.CycleOverlapSupport
import Solutions.QEDE060.PairingPatternMoment
import Solutions.QEDE060.TiltedPatternBounds

/-!
# Bounding intersecting cycle moments by fixed finite patterns

Each family is recorded by its local half-edge pattern, one injective
vertex labelling, and the finitely many local positions of its marked
cycles. The number of local positions depends only on the lengths and
multiplicities. The dense patterns all have vanishing expectations.
-/

namespace OpenProblems.QEDE060.CycleWitness

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : Pairing n}
variable {length multiplicity : ι → ℕ} {hLength : ∀ j, 0 < length j}

private def key (x : Fin n × Fin 5) : ℕ := 5 * x.1.val + x.2.val

private theorem key_injective : Function.Injective (key (n := n)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  change 5 * u.val + i.val = 5 * v.val + j.val at he
  have hi := i.isLt
  have hj := j.isLt
  have huv : u.val = v.val := by omega
  have hij : i.val = j.val := by omega
  exact Prod.ext (Fin.ext huv) (Fin.ext hij)

private abbrev EdgeStarts (a : MarkedChoices p length multiplicity hLength) :=
  {x : ↥(markedSupport a) // key x.val < key (p.partner x.val)}

private def edgeEnd (a : MarkedChoices p length multiplicity hLength)
    (x : EdgeStarts a × Bool) : ↥(markedSupport a) :=
  if x.2 then ⟨p.partner x.1.val.val, partner_mem_markedSupport a x.1.val.property⟩ else x.1.val

private theorem start_ne_other_end (a : MarkedChoices p length multiplicity hLength)
    (u v : EdgeStarts a) : u.val.val ≠ p.partner v.val.val := by
  intro h
  have hback : p.partner u.val.val = v.val.val := by rw [h,p.involutive]
  have hu := u.property
  change key u.val.val < key (p.partner u.val.val) at hu
  rw [hback,h] at hu
  exact lt_asymm v.property hu

private noncomputable def edgeEnds (a : MarkedChoices p length multiplicity hLength) :
    EdgeStarts a × Bool ≃ ↥(markedSupport a) :=
  Equiv.ofBijective (edgeEnd a) (by
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ h
      have hh := congrArg Subtype.val h
      cases x <;> cases y
      · exact Prod.ext (Subtype.ext (Subtype.ext hh)) rfl
      · exact False.elim (start_ne_other_end a u v hh)
      · exact False.elim (start_ne_other_end a v u hh.symm)
      · exact Prod.ext (Subtype.ext (Subtype.ext (p.involutive.injective hh))) rfl
    · intro x
      have hne : key x.val ≠ key (p.partner x.val) :=
        fun he => p.no_fixed x.val (key_injective he).symm
      rcases lt_or_gt_of_ne hne with hx | hx
      · exact ⟨(⟨x,hx⟩,false),rfl⟩
      · let y : ↥(markedSupport a) := ⟨p.partner x.val,partner_mem_markedSupport a x.property⟩
        have hy : key y.val < key (p.partner y.val) := by
          change key (p.partner x.val) < key (p.partner (p.partner x.val))
          rwa [p.involutive]
        exact ⟨(⟨y,hy⟩,true),Subtype.ext (p.involutive x.val)⟩)

private abbrev ShapeDimensions (B : ℕ) :=
  {d : Fin (B+1) × Fin (B+1) // d.1.val < d.2.val}

private abbrev ShapeCode (B : ℕ) :=
  Σ d : ShapeDimensions B, PairingPattern.Pattern d.val.1.val d.val.2.val

private abbrev LocalData (length multiplicity : ι → ℕ) (v : ℕ) :=
  MarkedPositions length multiplicity → Fin v × (Bool → Fin 5)

private abbrev capacity (length multiplicity : ι → ℕ) :=
  Fintype.card (MarkedPositions length multiplicity × Bool)

private abbrev Certificate (p : Pairing n) (length multiplicity : ι → ℕ) :=
  Σ z : ShapeCode (capacity length multiplicity),
    {u : Fin z.1.val.1.val ↪ Fin n // PairingPattern.Realizes z.2 p u} ×
      LocalData length multiplicity z.1.val.1.val

private def decode (c : Certificate p length multiplicity)
    (x : MarkedPositions length multiplicity × Bool) : Fin n × Fin 5 :=
  (c.2.1.val (c.2.2 x.1).1, (c.2.2 x.1).2 x.2)

omit [Fintype ι] in
private theorem markedStub_injective :
    Function.Injective (markedStub (p := p) (multiplicity := multiplicity) (hLength := hLength)) := by
  intro a b h
  funext j
  apply Function.Embedding.ext
  intro m
  apply Subtype.ext
  apply Prod.ext
  · apply Function.Embedding.ext
    intro i
    exact congrArg Prod.fst (congrFun h (⟨j,m,i⟩,false))
  · funext i
    apply Function.Embedding.ext
    intro t
    exact congrArg Prod.snd (congrFun h (⟨j,m,i⟩,t))

private theorem exists_certificate (a : MarkedChoices p length multiplicity hLength)
    (hl : Function.Injective length) (hIntersects : ¬MarkedDisjoint a) :
    ∃ c : Certificate p length multiplicity, decode c = markedStub a := by
  classical
  let S := markedSupport a
  let V := S.image Prod.fst
  let : Fintype (EdgeStarts a) := Fintype.ofFinite _
  let v := Fintype.card ↥V
  let e := Fintype.card (EdgeStarts a)
  have he : e * 2 = S.card := by
    have hc := Fintype.card_congr (edgeEnds a)
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using hc
  have hv : v = V.card := Fintype.card_coe _
  have hDense := markedSupport_card_gt_twice_vertices a hl hIntersects
  change 2 * V.card < S.card at hDense
  have hve : v < e := by omega
  have hS : S.card ≤ capacity length multiplicity := by
    exact (Finset.card_image_le).trans_eq Finset.card_univ
  have hV : V.card ≤ S.card := Finset.card_image_le
  have hvBound : v ≤ capacity length multiplicity := by omega
  have heBound : e ≤ capacity length multiplicity := by omega
  let ev := Fintype.equivFin ↥V
  let ee := Fintype.equivFin (EdgeStarts a)
  let codeVertex : Fin v ↪ Fin n := ev.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let indexOf (x : ↥S) : Fin v := ev ⟨x.val.1,Finset.mem_image_of_mem Prod.fst x.property⟩
  let abstract : ↥S ↪ Fin v × Fin 5 :=
    ⟨fun x => (indexOf x,x.val.2), by
      intro x y heq
      apply Subtype.ext
      apply Prod.ext
      · have hb := ev.injective (congrArg Prod.fst heq)
        exact congrArg Subtype.val hb
      · exact congrArg (fun z : Fin v × Fin 5 => z.2) heq⟩
  have hindex (x : ↥S) : codeVertex (indexOf x) = x.val.1 :=
    congrArg Subtype.val (ev.symm_apply_apply _)
  have habs (x : ↥S) : PairingPattern.transport codeVertex (abstract x) = x.val :=
    Prod.ext (hindex x) rfl
  let shape : PairingPattern.Pattern v e :=
    (ee.symm.prodCongr (Equiv.refl Bool)).toEmbedding.trans
      ((edgeEnds a).toEmbedding.trans abstract)
  have hshape : PairingPattern.Realizes shape p codeVertex := by
    intro j
    change p.partner (PairingPattern.transport codeVertex (abstract (edgeEnds a (ee.symm j,false)))) =
      PairingPattern.transport codeVertex (abstract (edgeEnds a (ee.symm j,true)))
    rw [habs,habs]
    rfl
  let dims : ShapeDimensions (capacity length multiplicity) :=
    ⟨(⟨v,by omega⟩,⟨e,by omega⟩),hve⟩
  let data : LocalData length multiplicity v := fun x =>
    (indexOf ⟨markedStub a (x,false),markedSupport_uses a x.1 x.2.1 x.2.2 false⟩,
      (a x.1 x.2.1).val.2 x.2.2)
  refine ⟨⟨⟨dims,shape⟩,⟨codeVertex,hshape⟩,data⟩, funext fun x => ?_⟩
  apply Prod.ext
  · exact hindex ⟨markedStub a (x.1,false),markedSupport_uses a x.1.1 x.1.2.1 x.1.2.2 false⟩
  · rfl

private theorem intersecting_le_card_certificates (p : Pairing n) (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (hl : Function.Injective length) :
    intersectingMarkedCount p length multiplicity hLength ≤ Nat.card (Certificate p length multiplicity) := by
  classical
  let code (a : {a : MarkedChoices p length multiplicity hLength // ¬MarkedDisjoint a}) :=
    (exists_certificate a.val hl a.property).choose
  have hcode (a : {a : MarkedChoices p length multiplicity hLength // ¬MarkedDisjoint a}) :
      decode (code a) = markedStub a.val := (exists_certificate a.val hl a.property).choose_spec
  apply Nat.card_le_card_of_injective code
  intro a b he
  apply Subtype.ext
  apply markedStub_injective
  rw [← hcode a, ← hcode b, he]

private theorem card_certificates (p : Pairing n) (length multiplicity : ι → ℕ) :
    Nat.card (Certificate p length multiplicity) =
      ∑ z : ShapeCode (capacity length multiplicity),
        PairingPattern.count z.2 p * Nat.card (LocalData length multiplicity z.1.val.1.val) := by
  classical
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro z _
  rw [Nat.card_prod, PairingPattern.count, ← Nat.card_coe_set_eq]
  rfl

open Filter Topology

/-- Intersecting families contribute zero to the limiting mixed factorial moments. -/
theorem tendsto_intersectingMean_even (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (hl : Function.Injective length) :
    Tendsto (fun m : ℕ => intersectingMean length multiplicity hLength (2*m)) atTop (𝓝 0) := by
  classical
  let bound (m : ℕ) := ∑ z : ShapeCode (capacity length multiplicity),
    (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ) * PairingPattern.mean z.2 (2*m)
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have h (z : ShapeCode (capacity length multiplicity)) :
        Tendsto (fun m : ℕ => (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ) *
          PairingPattern.mean z.2 (2*m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (PairingPattern.tendsto_mean_even_of_more_edges z.2 z.1.property)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ => h z)
  apply squeeze_zero' _ _ hlim
  · exact .of_forall fun m => div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  · refine .of_forall fun m => ?_
    unfold intersectingMean bound
    calc
      _ ≤ (∑ p : Pairing (2*m), ∑ z : ShapeCode (capacity length multiplicity),
          (PairingPattern.count z.2 p : ℝ) * (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ)) /
          Fintype.card (Pairing (2*m)) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro p _
        have h := (intersecting_le_card_certificates p length multiplicity hLength hl).trans_eq
          (card_certificates p length multiplicity)
        exact_mod_cast h
      _ = _ := by
        rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        unfold PairingPattern.mean
        rw [← Finset.sum_mul, div_eq_mul_inv]
        ring

/-- Ordinary mixed falling-factorial moments converge to the independent Poisson moments. -/
theorem tendsto_mixedMean_even (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (hl : Function.Injective length) :
    Tendsto (fun m : ℕ => mixedMean length multiplicity hLength (2*m)) atTop
      (𝓝 (∏ j, (4 ^ length j / (2 * length j : ℝ)) ^ multiplicity j)) :=
  tendsto_mixedMean_of_intersecting length multiplicity hLength
    (tendsto_intersectingMean_even length multiplicity hLength hl)

/-- The expected number of intersecting families under rainbow tilting vanishes. -/
theorem tendsto_tiltedIntersectingMean (length multiplicity : ι → ℕ)
    (hLength : ∀ j, 0 < length j) (hl : Function.Injective length) :
    Tendsto (fun m => (Pairing.experimentMulSix m).mean (fun p => Pairing.normalizedRainbow m p *
      (intersectingMarkedCount p length multiplicity hLength : ℝ))) atTop (𝓝 0) := by
  classical
  let bound (m : ℕ) := ∑ z : ShapeCode (capacity length multiplicity),
    (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ) * PairingPattern.tiltedMean z.2 m
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have h (z : ShapeCode (capacity length multiplicity)) :
        Tendsto (fun m => (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ) *
          PairingPattern.tiltedMean z.2 m) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (PairingPattern.tendsto_tiltedMean_of_more_edges z.2 z.1.property)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ => h z)
  have hw (m : ℕ) (p : Pairing (6*m)) : 0 ≤ Pairing.normalizedRainbow m p := by
    unfold Pairing.normalizedRainbow FiniteExperiment.mean
    exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ =>
      mul_nonneg ((Pairing.experimentMulSix m).mass_nonneg q) (Nat.cast_nonneg _))
  apply squeeze_zero' _ _ hlim
  · exact .of_forall fun m => Finset.sum_nonneg fun p _ => mul_nonneg
      ((Pairing.experimentMulSix m).mass_nonneg p) (mul_nonneg (hw m p) (Nat.cast_nonneg _))
  · refine .of_forall fun m => ?_
    let μ := Pairing.experimentMulSix m
    let w := Pairing.normalizedRainbow m
    let d (z : ShapeCode (capacity length multiplicity)) :=
      (Nat.card (LocalData length multiplicity z.1.val.1.val) : ℝ)
    change (∑ p : Pairing (6*m), μ.mass p * (w p * (intersectingMarkedCount p length multiplicity hLength : ℝ))) ≤ _
    calc
      _ ≤ ∑ p : Pairing (6*m), μ.mass p * (w p * ∑ z : ShapeCode (capacity length multiplicity),
          (PairingPattern.count z.2 p : ℝ) * d z) := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left _ (μ.mass_nonneg p)
        apply mul_le_mul_of_nonneg_left _ (hw m p)
        have h := (intersecting_le_card_certificates p length multiplicity hLength hl).trans_eq
          (card_certificates p length multiplicity)
        dsimp [d]
        exact_mod_cast h
      _ = bound m := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        change (∑ p : Pairing (6*m), μ.mass p * (w p * ((PairingPattern.count z.2 p : ℝ) * d z))) =
          d z * ∑ p : Pairing (6*m), μ.mass p * (w p * (PairingPattern.count z.2 p : ℝ))
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring

end OpenProblems.QEDE060.CycleWitness
