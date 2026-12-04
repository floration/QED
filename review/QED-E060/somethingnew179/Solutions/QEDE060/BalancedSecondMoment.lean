import Solutions.QEDE060.LabelledHistograms
import Solutions.QEDE060.LoopMoment
import Solutions.QEDE060.RainbowSpectralAssignment

/-!
# Exact second moment of balanced locally rainbow colourings
-/

open OpenProblems.QEDE060 Finset
open scoped Nat

namespace QEDE060.DoubleRainbow

abbrev JointLabel := ColourPair × FactorSpectrum

private def jointRainbowPair {m : ℕ} (p : Pairing (6 * m)) (c : Fin (6 * m) → ColourPair) : Prop :=
  (fun v => (c v).1) ∈ p.balancedRainbowColourings ∧
    (fun v => (c v).2) ∈ p.balancedRainbowColourings

private def balancedMargins (m : ℕ) (c : Fin (6 * m) → ColourPair) : Prop :=
  (∀ i, {v | (c v).1 = i}.ncard = 2 * m) ∧ (∀ j, {v | (c v).2 = j}.ncard = 2 * m)

private noncomputable def spectrumWeightFactor {n : ℕ} (c : Fin n → ColourPair) (s : Fin n → FactorSpectrum) : ℕ :=
  open Classical in
  if ∀ p q, assignedMass c s p q = assignedMass c s q p then
    (∏ v, spectrumWeight (s v)) * ∏ k : EdgeColours,
      (if tangentColourIndex k.1 < tangentColourIndex k.2 then assignedMass c s k.1 k.2 else 0)!
  else 0

/-- The integer contribution of a prescribed joint label at every vertex. -/
noncomputable def labelledSecondMomentTerm (m : ℕ) (f : Fin (6 * m) → JointLabel) : ℕ :=
  open Classical in
  if balancedMargins m (Prod.fst ∘ f) then spectrumWeightFactor (Prod.fst ∘ f) (Prod.snd ∘ f) else 0

private def joinFunctions {α β γ : Type*} : (α → β × γ) ≃ ((α → β) × (α → γ)) where
  toFun f := (Prod.fst ∘ f, Prod.snd ∘ f)
  invFun x := fun a => (x.1 a, x.2 a)
  left_inv f := by funext a; exact Prod.eta _
  right_inv _ := rfl

private def jointRainbowPairEquiv {m : ℕ} (p : Pairing (6 * m)) :
    {c : Fin (6 * m) → ColourPair // jointRainbowPair p c} ≃
      (p.balancedRainbowColourings × p.balancedRainbowColourings : Type) where
  toFun c := (⟨fun v => (c.val v).1, c.property.1⟩, ⟨fun v => (c.val v).2, c.property.2⟩)
  invFun c := ⟨fun v => (c.1.val v, c.2.val v), c.1.property, c.2.property⟩
  left_inv c := Subtype.ext (funext fun v => Prod.eta (c.val v))
  right_inv _ := rfl

private theorem ncard_jointRainbowPair {m : ℕ} (p : Pairing (6 * m)) :
    {c : Fin (6 * m) → ColourPair | jointRainbowPair p c}.ncard = p.balancedRainbowColourings.ncard ^ 2 := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card {c : Fin (6 * m) → ColourPair // jointRainbowPair p c} = _
  rw [Nat.card_congr (jointRainbowPairEquiv p), Nat.card_prod, Nat.card_coe_set_eq, pow_two]

private theorem ncard_doubleRainbowPairings {m : ℕ} (c : Fin (6 * m) → ColourPair) :
    {p : Pairing (6 * m) | jointRainbowPair p c}.ncard =
      ∑ s : Fin (6 * m) → FactorSpectrum, labelledSecondMomentTerm m (fun v => (c v, s v)) := by
  classical
  by_cases h : balancedMargins m c
  · have hset : {p : Pairing (6 * m) | jointRainbowPair p c} =
        {p | p.LocallyRainbow (fun v => (c v).1) ∧ p.LocallyRainbow (fun v => (c v).2)} := by
      ext p
      simp [jointRainbowPair, Pairing.balancedRainbowColourings, h.1, h.2]
    rw [hset, ← Nat.card_coe_set_eq]
    change Nat.card {p : Pairing (6 * m) // p.LocallyRainbow (fun v => (c v).1) ∧
      p.LocallyRainbow (fun v => (c v).2)} = _
    rw [← Nat.card_congr (locallyRainbowPairEquiv c), Nat.card_eq_fintype_card, Fintype.card_sigma]
    apply sum_congr rfl
    intro s _
    rw [← Nat.card_eq_fintype_card, card_hasAssignedSpectra_eq_if]
    exact (if_pos h).symm
  · have hset : {p : Pairing (6 * m) | jointRainbowPair p c} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun _ hp => h ⟨hp.1.2, hp.2.2⟩
    rw [hset, Set.ncard_empty]
    exact (sum_eq_zero fun _ _ => if_neg h).symm

/-- The exact finite second moment summed over labelled colour pairs and spectra. -/
theorem mean_count_squared_labelled (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ) ^ 2) =
      ((∑ f : Fin (6 * m) → JointLabel, labelledSecondMomentTerm m f : ℕ) : ℝ) /
        Fintype.card (Pairing (6 * m)) := by
  classical
  change (∑ p : Pairing (6 * m), (Fintype.card (Pairing (6 * m)) : ℝ)⁻¹ *
    (p.balancedRainbowColourings.ncard : ℝ) ^ 2) = _
  rw [← mul_sum]
  simp_rw [← Nat.cast_pow, ← ncard_jointRainbowPair]
  rw [Pairing.sum_ncard_comm (fun (p : Pairing (6 * m)) (c : Fin (6 * m) → ColourPair) => jointRainbowPair p c)]
  simp_rw [ncard_doubleRainbowPairings]
  push_cast
  have h := (joinFunctions (α := Fin (6 * m)) (β := ColourPair) (γ := FactorSpectrum)).symm.sum_comp
    (fun f => (labelledSecondMomentTerm m f : ℝ))
  rw [Fintype.sum_prod_type] at h
  rw [← h, div_eq_mul_inv]
  exact mul_comm _ _

abbrev JointHistogram (m : ℕ) := LabelledHistograms.Histogram JointLabel (Fintype.card (Fin (6 * m)))

def histogramCount {m : ℕ} (h : JointHistogram m) (l : JointLabel) : ℕ := (h.val l).val

def histogramHasBalancedMargins {m : ℕ} (h : JointHistogram m) : Prop :=
  (∀ i : Fin 3, (∑ l : JointLabel, if l.1.1 = i then histogramCount h l else 0) = 2 * m) ∧
    (∀ j : Fin 3, (∑ l : JointLabel, if l.1.2 = j then histogramCount h l else 0) = 2 * m)

def histogramEdgeMass {m : ℕ} (h : JointHistogram m) (p q : ColourPair) : ℕ :=
  if tangentAdjacent p q then
    ∑ l : JointLabel, histogramCount h l * (if l.1 = p then spectrumCount l.2 (tangentSlot p q) else 0)
  else 0

def histogramReciprocal {m : ℕ} (h : JointHistogram m) : Prop :=
  ∀ p q, histogramEdgeMass h p q = histogramEdgeMass h q p

def histogramMatchingMass {m : ℕ} (h : JointHistogram m) (k : EdgeColours) : ℕ :=
  if tangentColourIndex k.1 < tangentColourIndex k.2 then histogramEdgeMass h k.1 k.2 else 0

noncomputable def histogramSecondMomentTerm {m : ℕ} (h : JointHistogram m) : ℕ :=
  open Classical in
  if histogramHasBalancedMargins h then
    if histogramReciprocal h then
      (∏ l : JointLabel, spectrumWeight l.2 ^ histogramCount h l) * ∏ k : EdgeColours,
        (histogramMatchingMass h k)!
    else 0
  else 0

private theorem histogramMargins_iff {m : ℕ} (f : Fin (6 * m) → JointLabel) :
    histogramHasBalancedMargins (LabelledHistograms.histogramOf f) ↔ balancedMargins m (Prod.fst ∘ f) := by
  have hrow (i : Fin 3) : {v : Fin (6 * m) | ((Prod.fst ∘ f) v).1 = i}.ncard =
      ∑ l : JointLabel, if l.1.1 = i then histogramCount (LabelledHistograms.histogramOf f) l else 0 :=
    LabelledHistograms.comp_fibreSize f (fun l => l.1.1) i
  have hcol (i : Fin 3) : {v : Fin (6 * m) | ((Prod.fst ∘ f) v).2 = i}.ncard =
      ∑ l : JointLabel, if l.1.2 = i then histogramCount (LabelledHistograms.histogramOf f) l else 0 :=
    LabelledHistograms.comp_fibreSize f (fun l => l.1.2) i
  simp only [histogramHasBalancedMargins, balancedMargins, hrow, hcol]

private theorem histogramEdgeMass_eq_assignedMass {m : ℕ} (f : Fin (6 * m) → JointLabel) (p q : ColourPair) :
    histogramEdgeMass (LabelledHistograms.histogramOf f) p q = assignedMass (Prod.fst ∘ f) (Prod.snd ∘ f) p q := by
  by_cases h : tangentAdjacent p q
  · rw [histogramEdgeMass, assignedMass, if_pos h, if_pos h, colourClass, sum_filter]
    exact (LabelledHistograms.sum_comp_fibreSize f
      (fun l => if l.1 = p then spectrumCount l.2 (tangentSlot p q) else 0)).symm
  · simp [histogramEdgeMass, assignedMass, h]

private theorem labelledSecondMomentTerm_eq_histogram {m : ℕ} (f : Fin (6 * m) → JointLabel) :
    labelledSecondMomentTerm m f = histogramSecondMomentTerm (LabelledHistograms.histogramOf f) := by
  have hprod : (∏ v, spectrumWeight ((Prod.snd ∘ f) v)) =
      ∏ l : JointLabel, spectrumWeight l.2 ^ histogramCount (LabelledHistograms.histogramOf f) l :=
    LabelledHistograms.prod_comp_fibreSize f (fun l => spectrumWeight l.2)
  by_cases h : balancedMargins m (Prod.fst ∘ f)
  · simp only [labelledSecondMomentTerm, histogramSecondMomentTerm, if_pos h,
      if_pos ((histogramMargins_iff f).mpr h), spectrumWeightFactor, histogramReciprocal,
      histogramMatchingMass, histogramEdgeMass_eq_assignedMass, hprod]
  · have hh : ¬ histogramHasBalancedMargins (LabelledHistograms.histogramOf f) :=
      fun z => h ((histogramMargins_iff f).mp z)
    simp only [labelledSecondMomentTerm, histogramSecondMomentTerm, if_neg h, if_neg hh]

/-- The exact finite second moment summed over the spectrum multiplicities in equation (4.6). -/
theorem mean_count_squared_histogram (m : ℕ) :
    (Pairing.experimentMulSix m).mean (fun p => (p.balancedRainbowColourings.ncard : ℝ) ^ 2) =
      ((∑ h : JointHistogram m, Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) /
        Fintype.card (Pairing (6 * m)) := by
  rw [mean_count_squared_labelled]
  have h := LabelledHistograms.sum_histograms (α := Fin (6 * m))
    (fun h : JointHistogram m => histogramSecondMomentTerm h)
  conv_lhs =>
    arg 1
    arg 1
    simp only [labelledSecondMomentTerm_eq_histogram]
    rw [h]
  rfl


/-- A pairing compatible with both labelled balanced colourings and their
assigned joint spectra. -/
def labelledJointPairing {m : ℕ} (f : Fin (6*m) → JointLabel) (p : Pairing (6*m)) : Prop :=
  jointRainbowPair p (Prod.fst ∘ f) ∧ hasAssignedSpectra (Prod.fst ∘ f) (Prod.snd ∘ f) p

/-- Each ordered pair of rainbow colourings of a pairing has a unique
associated joint spectrum at every vertex. -/
noncomputable def labelledJointPairingEquiv (m : ℕ) :
    (Σ f : Fin (6*m) → JointLabel, {p : Pairing (6*m) // labelledJointPairing f p}) ≃
      (Σ p : Pairing (6*m), (p.balancedRainbowColourings × p.balancedRainbowColourings : Type)) := by
  let F (z : Σ f : Fin (6*m) → JointLabel, {p : Pairing (6*m) // labelledJointPairing f p}) :
      Σ p : Pairing (6*m), (p.balancedRainbowColourings × p.balancedRainbowColourings : Type) :=
    ⟨z.2.val, jointRainbowPairEquiv z.2.val ⟨Prod.fst ∘ z.1,z.2.property.1⟩⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨f,p⟩ ⟨g,q⟩ h
    have hp : p.val = q.val := congrArg Sigma.fst h
    have hc : Prod.fst ∘ f = Prod.fst ∘ g := by
      funext i
      exact Prod.ext (congrArg (fun z => z.2.1.val i) h) (congrArg (fun z => z.2.2.val i) h)
    have hs : Prod.snd ∘ f = Prod.snd ∘ g := by
      funext i
      apply Subtype.ext
      have ha := p.property.2.2 i
      have hb := q.property.2.2 i
      rw [hp,hc] at ha
      exact ha.symm.trans hb
    have hfg : f = g := funext fun i => Prod.ext (congrFun hc i) (congrFun hs i)
    subst g
    exact congrArg (Sigma.mk f) (Subtype.ext hp)
  · rintro ⟨p,c,d⟩
    let C : Fin (6*m) → ColourPair := fun i => (c.val i,d.val i)
    obtain ⟨s,hs⟩ := (locallyRainbow_pair_iff C p).mp ⟨c.property.1,d.property.1⟩
    exact ⟨⟨fun i => (C i,s i),⟨p,⟨c.property,d.property⟩,hs⟩⟩,rfl⟩

theorem card_labelledJointPairing (m : ℕ) (f : Fin (6*m) → JointLabel) :
    Nat.card {p : Pairing (6*m) // labelledJointPairing f p} = labelledSecondMomentTerm m f := by
  classical
  by_cases hb : balancedMargins m (Prod.fst ∘ f)
  · have he (p : Pairing (6*m)) : labelledJointPairing f p ↔
        hasAssignedSpectra (Prod.fst ∘ f) (Prod.snd ∘ f) p := by
      constructor
      · exact fun h => h.2
      · intro hp
        obtain ⟨ha,hc⟩ := (locallyRainbow_pair_iff (Prod.fst ∘ f) p).mpr ⟨_,hp⟩
        exact ⟨⟨⟨ha,hb.1⟩,⟨hc,hb.2⟩⟩,hp⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight he), card_hasAssignedSpectra_eq_if,
      labelledSecondMomentTerm, if_pos hb]
    rfl
  · let : IsEmpty {p : Pairing (6*m) // labelledJointPairing f p} :=
      ⟨fun p => hb ⟨p.property.1.1.2,p.property.1.2.2⟩⟩
    rw [labelledSecondMomentTerm, if_neg hb, Nat.card_eq_fintype_card]
    simp

open Classical in
/-- The histogram count remains exact when every ordered colouring pair
is weighted by a function of its observed joint histogram. -/
theorem sum_labelledJointPairings_histogram_weight (m : ℕ) (W : JointHistogram m → ℝ) :
    (∑ f : Fin (6*m) → JointLabel, ∑ _p : {p : Pairing (6*m) // labelledJointPairing f p},
      W (LabelledHistograms.histogramOf f)) =
      ∑ h : JointHistogram m,
        ((Nat.multinomial univ (histogramCount h) * histogramSecondMomentTerm h : ℕ) : ℝ) * W h := by
  classical
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_labelledJointPairing, labelledSecondMomentTerm_eq_histogram]
  let weightedTerm : JointHistogram m → ℝ := fun h => (histogramSecondMomentTerm h : ℝ) * W h
  let (h : JointHistogram m) : Fintype
      {f : Fin (6*m) → JointLabel // LabelledHistograms.histogramOf f = h} := Fintype.ofFinite _
  calc
    _ = ∑ z : Σ h : JointHistogram m, {f : Fin (6*m) → JointLabel // LabelledHistograms.histogramOf f = h},
        weightedTerm (LabelledHistograms.histogramOf z.2.val) :=
      ((Equiv.sigmaFiberEquiv
        (LabelledHistograms.histogramOf : (Fin (6*m) → JointLabel) → JointHistogram m)).sum_comp
          (fun f => weightedTerm (LabelledHistograms.histogramOf f))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro h _
      have hh (f : {f : Fin (6*m) → JointLabel // LabelledHistograms.histogramOf f = h}) :
          weightedTerm (LabelledHistograms.histogramOf f.val) = weightedTerm h := congrArg weightedTerm f.property
      simp only [hh, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        LabelledHistograms.card_histogramFibre, Nat.cast_mul, weightedTerm, mul_assoc]
      rfl

end QEDE060.DoubleRainbow
