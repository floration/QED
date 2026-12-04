import Solutions.QEDE060.ColourCyclePlacements
import Solutions.QEDE060.MarkedCycleProfileLimit

/-!
# Fixed-colour disjoint cycle profiles

Every slot on a marked vertex is forced forward or backward according to
the colour of its prescribed mate. Neither the count of selected slots
nor the resulting local polynomial depends on the particular placement.
-/

namespace OpenProblems.QEDE060.Rainbow

open Filter Polynomial
open scoped Nat Topology

variable {ι : Type*} {m : ℕ} {colour : ι → Fin 3}

private def cycleMate (σ : Equiv.Perm ι) (x : ι × Bool) : ι × Bool :=
  if x.2 then (σ.symm x.1,false) else (σ x.1,true)

private theorem cycleMate_involutive (σ : Equiv.Perm ι) : Function.Involutive (cycleMate σ) := by
  rintro ⟨i,b⟩
  cases b <;> simp [cycleMate]

private theorem cycleMate_ne (σ : Equiv.Perm ι) (x : ι × Bool) : cycleMate σ x ≠ x := by
  rcases x with ⟨i,b⟩
  intro h
  cases b <;> simpa [cycleMate] using congrArg Prod.snd h

def cycleStub (l : PlacementOf colour m) : (ι × Bool) ↪ HalfEdge m :=
  ⟨fun x => ((l.val.1 x.1).1,(l.val.1 x.1).2,l.val.2 x.1 x.2), by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hij : i = j := l.val.1.injective (Prod.ext (congrArg (fun x : HalfEdge m => x.1) h)
      (congrArg (fun x : HalfEdge m => x.2.1) h))
    subst j
    exact Prod.ext rfl ((l.val.2 i).injective (congrArg (fun x : HalfEdge m => x.2.2) h))⟩

private noncomputable def cyclePairs (σ : Equiv.Perm ι) (l : PlacementOf colour m) :
    PerfectPairing (Set.range (cycleStub l)) := by
  let e := Equiv.ofInjective (cycleStub l) (cycleStub l).injective
  refine PerfectPairing.ofInvolutive (fun x => e (cycleMate σ (e.symm x))) ?_ ?_
  · intro x
    change e (cycleMate σ (e.symm (e (cycleMate σ (e.symm x))))) = x
    rw [Equiv.symm_apply_apply,cycleMate_involutive,Equiv.apply_symm_apply]
  · intro x h
    apply cycleMate_ne σ (e.symm x)
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm h

private theorem cyclePairs_apply (σ : Equiv.Perm ι) (l : PlacementOf colour m) (x : ι × Bool) :
    ((cyclePairs σ l).val ⟨cycleStub l x,⟨x,rfl⟩⟩).val = cycleStub l (cycleMate σ x) := by
  let e := Equiv.ofInjective (cycleStub l) (cycleStub l).injective
  change (e (cycleMate σ (e.symm (e x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Proper vertex colours around every directed prescribed cycle. -/
def ProperCycleColour (σ : Equiv.Perm ι) (colour : ι → Fin 3) : Prop :=
  ∀ i, colour (σ i) ≠ colour i

instance [Fintype ι] (σ : Equiv.Perm ι) : DecidablePred (ProperCycleColour σ) := fun c =>
  inferInstanceAs (Decidable (∀ i, c (σ i) ≠ c i))

private theorem cyclePairs_proper (σ : Equiv.Perm ι) (l : PlacementOf colour m)
    (hc : ProperCycleColour σ colour) : ProperPrescribed (cyclePairs σ l) := by
  rintro ⟨_,⟨⟨i,b⟩,rfl⟩⟩
  rw [cyclePairs_apply]
  change (l.val.1 (cycleMate σ (i,b)).1).1 ≠ (l.val.1 i).1
  simp only [l.property]
  cases b
  · exact hc i
  · simpa only [cycleMate, if_true, Equiv.apply_symm_apply] using (hc (σ.symm i)).symm

private noncomputable def forwardSlots (σ : Equiv.Perm ι) (colour : ι → Fin 3) (i : ι) : Finset Bool := by
  classical
  exact Finset.univ.filter fun b => colour (cycleMate σ (i,b)).1 = finRotate 3 (colour i)

private theorem colour_stub (l : PlacementOf colour m) (x : ι × Bool) :
    (cycleStub l x).1 = colour x.1 := l.property x.1

private theorem cyclePairs_forcedIn (σ : Equiv.Perm ι) (l : PlacementOf colour m) (i : ι) :
    forcedIn (cyclePairs σ l) (colour i) (l.val.1 i).2 =
      (forwardSlots σ colour i).map (l.val.2 i) := by
  classical
  ext t
  rw [mem_forcedIn,Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨j,b⟩,hx⟩,ht⟩
    have hji : j = i := l.val.1.injective
      (Prod.ext ((congrArg Prod.fst hx).trans (l.property i).symm)
        (congrArg (fun x : HalfEdge m => x.2.1) hx))
    subst j
    have hb : l.val.2 i b = t := congrArg (fun x : HalfEdge m => x.2.2) hx
    refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hb⟩
    have htag : requiredTag (cyclePairs σ l) ⟨cycleStub l (i,b),⟨(i,b),rfl⟩⟩ = .inl (colour i) := by
      simpa only [hx] using ht
    simpa only [requiredTag,cyclePairs_apply,colour_stub,ite_eq_left_iff,Sum.inr_ne_inl,imp_false,
      not_not] using htag
  · rintro ⟨b,hb,rfl⟩
    have hb' := (Finset.mem_filter.mp hb).2
    have he : cycleStub l (i,b) = (colour i,(l.val.1 i).2,l.val.2 i b) :=
      Prod.ext (l.property i) rfl
    rw [← he]
    refine ⟨⟨(i,b),rfl⟩,?_⟩
    simp only [requiredTag,cyclePairs_apply,colour_stub,hb',if_true]

private theorem cyclePairs_forcedOut (σ : Equiv.Perm ι) (l : PlacementOf colour m) (i : ι) :
    forcedOut (cyclePairs σ l) (colour i) (l.val.1 i).2 =
      (Finset.univ \ forwardSlots σ colour i).map (l.val.2 i) := by
  classical
  ext t
  rw [mem_forcedOut,Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨j,b⟩,hx⟩,ht⟩
    have hji : j = i := l.val.1.injective
      (Prod.ext ((congrArg Prod.fst hx).trans (l.property i).symm)
        (congrArg (fun x : HalfEdge m => x.2.1) hx))
    subst j
    have hb : l.val.2 i b = t := congrArg (fun x : HalfEdge m => x.2.2) hx
    refine ⟨b,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,hb⟩
    have htag : requiredTag (cyclePairs σ l) ⟨cycleStub l (i,b),⟨(i,b),rfl⟩⟩ =
        .inr ((finRotate 3).symm (colour i)) := by
      simpa only [hx] using ht
    simp only [forwardSlots,Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [requiredTag,cyclePairs_apply,colour_stub,ite_eq_right_iff,Sum.inl_ne_inr,imp_false] using htag
  · rintro ⟨b,hb,rfl⟩
    have hb' : colour (cycleMate σ (i,b)).1 ≠ finRotate 3 (colour i) := by
      simpa only [forwardSlots,Finset.mem_filter,Finset.mem_univ,true_and] using (Finset.mem_sdiff.mp hb).2
    have he : cycleStub l (i,b) = (colour i,(l.val.1 i).2,l.val.2 i b) :=
      Prod.ext (l.property i) rfl
    rw [← he]
    refine ⟨⟨(i,b),rfl⟩,?_⟩
    simp only [requiredTag,cyclePairs_apply,colour_stub,hb',if_false]

private noncomputable abbrev forwardCount (σ : Equiv.Perm ι) (colour : ι → Fin 3) (i : ι) : ℕ :=
  (forwardSlots σ colour i).card

private theorem forwardCount_le (σ : Equiv.Perm ι) (colour : ι → Fin 3) (i : ι) :
    forwardCount σ colour i ≤ 2 := by
  simpa only [Fintype.card_bool] using Finset.card_le_univ (forwardSlots σ colour i)

/-- Placement-independent marking polynomial for the two slots of one vertex. -/
noncomputable def cycleLocalPolynomial (σ : Equiv.Perm ι) (colour : ι → Fin 3) (i : ι) : ℤ[X] := by
  classical
  let r := forwardCount σ colour i
  exact X^r * (X+1)^3 - (if r = 0 then 1 else 0) - (if r = 2 then X^5 else 0)

private theorem cyclePairs_localPolynomial (σ : Equiv.Perm ι) (l : PlacementOf colour m) (i : ι) :
    forcedPolynomial (forcedIn (cyclePairs σ l) (colour i) (l.val.1 i).2)
      (forcedOut (cyclePairs σ l) (colour i) (l.val.1 i).2) = cycleLocalPolynomial σ colour i := by
  classical
  rw [forcedPolynomial_eq _ _ (forcedIn_disjoint_forcedOut _ _ _),cyclePairs_forcedIn,
    cyclePairs_forcedOut,cycleLocalPolynomial]
  have hr := forwardCount_le σ colour i
  have hc : (Finset.univ \ forwardSlots σ colour i).card = 2 - forwardCount σ colour i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_bool]
  have heA : (forwardSlots σ colour i).map (l.val.2 i) = ∅ ↔ forwardCount σ colour i = 0 := by
    rw [← Finset.card_eq_zero,Finset.card_map]
  have heB : (Finset.univ \ forwardSlots σ colour i).map (l.val.2 i) = ∅ ↔ forwardCount σ colour i = 2 := by
    rw [← Finset.card_eq_zero,Finset.card_map,hc]
    omega
  simp only [Finset.card_map,hc,heA,heB]
  rw [show 5 - (forwardCount σ colour i + (2 - forwardCount σ colour i)) = 3 by omega]

private theorem cyclePairs_cover (l : PlacementOf colour m) (c : Fin 3)
    (x : Set.range (cycleStub l)) (hx : x.val.1 = c) : x.val.2.1 ∈ Set.range (fibreOf l c) := by
  rcases x with ⟨_,⟨⟨i,b⟩,rfl⟩⟩
  exact ⟨⟨i,(l.property i).symm.trans hx⟩,rfl⟩

/-- The product of marked vertex polynomials in a single colour class. -/
noncomputable def cycleColourPolynomial [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (c : Fin 3) : ℤ[X] := by
  classical
  exact ∏ i : Fibre colour c, cycleLocalPolynomial σ colour i.val

/-- The number of used pairs in this colour bucket, as read from the colour word. -/
noncomputable def cycleColourUsed [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (c : Fin 3) : ℕ := by
  classical
  exact ∑ i : Fibre colour c, forwardCount σ colour i.val

private theorem cyclePairs_product [Fintype ι] (σ : Equiv.Perm ι) (l : PlacementOf colour m)
    (c : Fin 3) :
    (∏ v, forcedPolynomial (forcedIn (cyclePairs σ l) c v) (forcedOut (cyclePairs σ l) c v)) =
      rainbowVertexPolynomial ^ (2*m - Nat.card (Fibre colour c)) * cycleColourPolynomial σ colour c := by
  classical
  rw [prod_forcedPolynomial_of_cover _ _ (fibreOf l c) (cyclePairs_cover l c),Nat.card_eq_fintype_card]
  congr 1
  apply Finset.prod_congr rfl
  rintro ⟨i,hi⟩ _
  subst c
  exact cyclePairs_localPolynomial σ l i

private theorem cyclePairs_used [Fintype ι] (σ : Equiv.Perm ι) (l : PlacementOf colour m)
    (c : Fin 3) : usedBucket (cyclePairs σ l) c = cycleColourUsed σ colour c := by
  classical
  let t := (Finset.univ : Finset (Fibre colour c)).map (fibreOf l c)
  let f (v : Fin (2*m)) := (forcedIn (cyclePairs σ l) c v).card
  have he (v : Fin (2*m)) (hv : v ∈ Finset.univ \ t) : f v = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨hx,_⟩ := (mem_forcedIn _ _ _ _).mp hj
    obtain ⟨i,hi⟩ := cyclePairs_cover l c ⟨(c,v,j),hx⟩ rfl
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  change usedBucket (cyclePairs σ l) c = _
  rw [usedBucket_eq_sum_forcedIn]
  change (∑ v, f v) = _
  rw [← Finset.sum_sdiff (Finset.subset_univ t),Finset.sum_eq_zero he,zero_add]
  dsimp only [t]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨i,hi⟩ _
  subst c
  change (forcedIn (cyclePairs σ l) (colour i) (l.val.1 i).2).card = forwardCount σ colour i
  rw [cyclePairs_forcedIn,Finset.card_map]

/-- A canonical rainbow pairing together with prescribed cycle edges. -/
abbrev PrescribedColourCycle (σ : Equiv.Perm ι) (l : PlacementOf colour m) :=
  {p : PerfectPairing (HalfEdge m) // LocallyRainbow p ∧
    ∀ i, p.val (cycleStub l (i,false)) = cycleStub l (σ i,true)}

private noncomputable def colourCycleEquiv (σ : Equiv.Perm ι) (l : PlacementOf colour m) :
    PrescribedRainbow (cyclePairs σ l) ≃ PrescribedColourCycle σ l := by
  refine Equiv.subtypeEquivRight fun p => and_congr_right fun _ => ?_
  constructor
  · intro h i
    simpa only [cyclePairs_apply,cycleMate,Bool.false_eq_true,if_false] using
      h ⟨cycleStub l (i,false),⟨(i,false),rfl⟩⟩
  · intro h x
    rcases x with ⟨_,⟨⟨i,b⟩,rfl⟩⟩
    rw [cyclePairs_apply]
    cases b
    · exact h i
    · change p.val (cycleStub l (i,true)) = cycleStub l (σ.symm i,false)
      rw [← show p.val (cycleStub l (σ.symm i,false)) = cycleStub l (i,true) from
        (h (σ.symm i)).trans (by rw [Equiv.apply_symm_apply]),p.involutive]

open MarkedRainbowCoefficient FirstMomentCoefficient

theorem card_prescribedColourCycle [Fintype ι] (σ : Equiv.Perm ι) (l : PlacementOf colour m)
    (hc : ProperCycleColour σ colour) :
    (Nat.card (PrescribedColourCycle σ l) : ℤ) =
      (∏ c, markedCoefficient (cycleColourPolynomial σ colour c) (Nat.card (Fibre colour c)) 0 m) *
        ∏ c, ((5*m-cycleColourUsed σ colour c)! : ℤ) := by
  rw [← Nat.card_congr (colourCycleEquiv σ l),card_prescribedRainbow_coefficient _ (cyclePairs_proper σ l hc)]
  have hm : (5 * (m : ℤ)).toNat = 5 * m := by omega
  simp only [cyclePairs_product,cyclePairs_used,markedCoefficient,sub_zero,hm]

theorem sum_cycleColourUsed [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (hc : ProperCycleColour σ colour) : (∑ c, cycleColourUsed σ colour c) = Fintype.card ι := by
  classical
  let e : ι ↪ Fin (2*Fintype.card ι) := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.castLEEmb (by omega))
  let l : PlacementOf colour (Fintype.card ι) := ⟨(⟨fun i => (colour i,e i),fun _ _ h =>
    e.injective (congrArg Prod.snd h)⟩,fun _ => ⟨fun b => if b then 1 else 0,by decide⟩),fun _ => rfl⟩
  have h := twice_sum_usedBucket (cyclePairs σ l) (cyclePairs_proper σ l hc)
  rw [← Nat.card_congr (Equiv.ofInjective (cycleStub l) (cycleStub l).injective),
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,mul_comm _ 2] at h
  simp_rw [cyclePairs_used] at h
  omega

/-- Expected number of rooted cycle placements of this colour type in the fixed-colour law. -/
noncomputable def meanColourProfile [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3) (m : ℕ) : ℝ :=
  (Nat.card (Σ l : PlacementOf colour m, PrescribedColourCycle σ l) : ℝ) /
    ({p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard : ℝ)

private theorem meanColourProfile_eq [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (hc : ProperCycleColour σ colour) (m : ℕ) :
    meanColourProfile σ colour m = (20 : ℝ)^(Fintype.card ι) * ∏ c,
      ((2*m : ℕ).descFactorial (Nat.card (Fibre colour c)) : ℝ) *
        ((markedCoefficient (cycleColourPolynomial σ colour c) (Nat.card (Fibre colour c)) 0 m : ℝ) /
          (coefficient m : ℝ)) * (((5*m-cycleColourUsed σ colour c)! : ℝ) / ((5*m)! : ℝ)) := by
  classical
  have hn (l : PlacementOf colour m) : (Nat.card (PrescribedColourCycle σ l) : ℝ) =
      (∏ c, (markedCoefficient (cycleColourPolynomial σ colour c) (Nat.card (Fibre colour c)) 0 m : ℝ)) *
        ∏ c, ((5*m-cycleColourUsed σ colour c)! : ℝ) := by
    exact_mod_cast card_prescribedColourCycle σ l hc
  have hd : ({p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard : ℝ) =
      (coefficient m : ℝ)^3 * ((5*m)! : ℝ)^3 := by
    rw [coefficient,rainbowVertexPolynomial_eq]
    exact_mod_cast card_locallyRainbow m
  unfold meanColourProfile
  rw [Nat.card_sigma,Nat.cast_sum,hd]
  simp_rw [hn]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,card_placement]
  push_cast
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-- Limit of the rooted disjoint-cycle contribution for an arbitrary fixed proper colour word. -/
theorem tendsto_meanColourProfile [Fintype ι] (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (hc : ProperCycleColour σ colour) :
    Tendsto (meanColourProfile σ colour) atTop (𝓝 ((8 : ℝ)^Fintype.card ι * ∏ c,
      (((cycleColourPolynomial σ colour c).eval 1 : ℤ) : ℝ) / 30^(Nat.card (Fibre colour c)))) := by
  have hs := sum_card_colour_fibres colour
  have hl := tendsto_colour_profile_weight (cycleColourPolynomial σ colour)
    (fun c => Nat.card (Fibre colour c)) (cycleColourUsed σ colour) (fun _ => 0)
    ((sum_cycleColourUsed σ colour hc).trans hs.symm)
  simp only [hs] at hl
  exact hl.congr' (Eventually.of_forall fun m => (meanColourProfile_eq σ colour hc m).symm)

/-- With two marked neighbours the local factor is seven or eight. -/
theorem cycleLocalPolynomial_eval_one (σ : Equiv.Perm ι) (colour : ι → Fin 3)
    (hc : ProperCycleColour σ colour) (i : ι) :
    (cycleLocalPolynomial σ colour i).eval 1 =
      if colour (σ.symm i) = colour (σ i) then 7 else 8 := by
  classical
  have hr : forwardCount σ colour i =
      (if colour (σ.symm i) = finRotate 3 (colour i) then 1 else 0) +
      (if colour (σ i) = finRotate 3 (colour i) then 1 else 0) := by
    unfold forwardCount forwardSlots
    rw [Finset.card_filter,Fintype.sum_bool]
    rfl
  have hprev : colour (σ.symm i) ≠ colour i := by
    simpa only [Equiv.apply_symm_apply] using (hc (σ.symm i)).symm
  have hnext := hc i
  have he : ∀ c d e : Fin 3, d ≠ c → e ≠ c →
      ((if d = finRotate 3 c then (1 : ℤ) else 0) = (if e = finRotate 3 c then 1 else 0) ↔ d = e) := by
    decide
  have hEq := (he _ _ _ hprev hnext).symm
  by_cases hp : colour (σ.symm i) = finRotate 3 (colour i) <;>
    by_cases hn : colour (σ i) = finRotate 3 (colour i) <;>
    simp only [cycleLocalPolynomial,hr,hEq,hp,hn,if_pos] <;> norm_num
  exact fun h => hn (h.symm.trans (finRotate_apply (colour i)).symm)

/-- Rooted cycle placements, with no restriction on their vertex colours. -/
abbrev placementWithColour (l : ColourPlacement ι m) : PlacementOf (fun i => (l.1 i).1) m :=
  ⟨l,fun _ => rfl⟩

def canonicalRealizes (σ : Equiv.Perm ι) (q : PerfectPairing (HalfEdge m))
    (l : ColourPlacement ι m) : Prop :=
  ∀ i, q.val (cycleStub (placementWithColour l) (i,false)) =
    cycleStub (placementWithColour l) (σ i,true)

noncomputable def canonicalRootedCount (σ : Equiv.Perm ι) (q : PerfectPairing (HalfEdge m)) : ℕ :=
  {l | canonicalRealizes σ q l}.ncard

noncomputable def meanCanonicalRooted [Fintype ι] (σ : Equiv.Perm ι) (m : ℕ) : ℝ :=
  (Nat.card (Σ l : ColourPlacement ι m, PrescribedColourCycle σ
    (placementWithColour l)) : ℝ) /
    ({p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard : ℝ)

open Classical in
theorem meanCanonicalRooted_eq_pairing_sum [Fintype ι] (σ : Equiv.Perm ι) (m : ℕ) :
    meanCanonicalRooted σ m =
      (∑ q : {p : PerfectPairing (HalfEdge m) // LocallyRainbow p},
        (canonicalRootedCount σ q.val : ℝ)) /
        ({p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard : ℝ) := by
  classical
  let e : (Σ l : ColourPlacement ι m, PrescribedColourCycle σ (placementWithColour l)) ≃
      (Σ q : {p : PerfectPairing (HalfEdge m) // LocallyRainbow p},
        {l : ColourPlacement ι m // canonicalRealizes σ q.val l}) :=
    ⟨fun z => ⟨⟨z.2.val,z.2.property.1⟩,⟨z.1,z.2.property.2⟩⟩,
      fun z => ⟨z.2.val,⟨z.1.val,z.1.property,z.2.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  rw [meanCanonicalRooted,Nat.card_congr e,Nat.card_sigma,Nat.cast_sum]
  simp only [canonicalRootedCount,← Nat.card_coe_set_eq]
  rfl

private noncomputable def allColourCycleEquiv (σ : Equiv.Perm ι) (m : ℕ) :
    (Σ l : ColourPlacement ι m, PrescribedColourCycle σ
      (⟨l,fun _ => rfl⟩ : PlacementOf (fun i => (l.1 i).1) m)) ≃
      (Σ c : {colour : ι → Fin 3 // ProperCycleColour σ colour},
        Σ l : PlacementOf c.val m, PrescribedColourCycle σ l) where
  toFun z := by
    have hc : ProperCycleColour σ (fun i => (z.1.1 i).1) := by
      intro i
      have h := (locallyRainbow_iff_proper_all z.2.val).mp z.2.property.1
      have hx := h.1 (cycleStub ⟨z.1,fun _ => rfl⟩ (i,false))
      rw [z.2.property.2 i] at hx
      exact hx.symm
    exact ⟨⟨_,hc⟩,⟨z.1,fun _ => rfl⟩,z.2⟩
  invFun z := ⟨z.2.1.val,z.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨c,hc⟩,⟨⟨l,hl⟩,p⟩⟩
    have he : c = fun i => (l.1 i).1 := funext fun i => (hl i).symm
    subst c
    rfl

open Classical in
theorem meanCanonicalRooted_eq_sum [Fintype ι] (σ : Equiv.Perm ι) (m : ℕ) :
    meanCanonicalRooted σ m =
      ∑ c : {colour : ι → Fin 3 // ProperCycleColour σ colour}, meanColourProfile σ c.val m := by
  classical
  unfold meanCanonicalRooted meanColourProfile
  rw [Nat.card_congr (allColourCycleEquiv σ m),Nat.card_sigma,Nat.cast_sum]
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Disjoint marked cycles in the canonical law converge to the weighted colour-word sum. -/
noncomputable def colourWordSum [Fintype ι] (σ : Equiv.Perm ι) : ℝ := by
  classical
  exact ∑ c : {colour : ι → Fin 3 // ProperCycleColour σ colour},
    ∏ i, (if c.val (σ.symm i) = c.val (σ i) then 28/15 else 32/15 : ℝ)

theorem colourWordSum_eq [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    colourWordSum σ = ∑ c : {colour : ι → Fin 3 // ProperCycleColour σ colour},
      ∏ i, (if c.val (σ.symm i) = c.val (σ i) then 28/15 else 32/15 : ℝ) := by
  classical
  unfold colourWordSum
  apply Finset.sum_congr
  · ext c
    simp
  · intro c _
    rfl

theorem tendsto_meanCanonicalRooted [Fintype ι] (σ : Equiv.Perm ι) :
    Tendsto (meanCanonicalRooted σ) atTop (𝓝 (colourWordSum σ)) := by
  classical
  unfold colourWordSum
  have h := tendsto_finsetSum (Finset.univ : Finset {colour : ι → Fin 3 // ProperCycleColour σ colour})
    (fun c _ => tendsto_meanColourProfile σ c.val c.property)
  have he (c : {colour : ι → Fin 3 // ProperCycleColour σ colour}) : (8 : ℝ)^Fintype.card ι *
      (∏ j, (((cycleColourPolynomial σ c.val j).eval 1 : ℤ) : ℝ) / 30^(Nat.card (Fibre c.val j))) =
        ∏ i, (if c.val (σ.symm i) = c.val (σ i) then 28/15 else 32/15 : ℝ) := by
    simp only [cycleColourPolynomial,Polynomial.eval_prod,Int.cast_prod,Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum,sum_card_colour_fibres]
    rw [← Fintype.prod_sigma (fun z : Σ j, Fibre c.val j =>
        (((cycleLocalPolynomial σ c.val z.2.val).eval 1 : ℤ) : ℝ)),
      Fintype.prod_equiv (Equiv.sigmaFiberEquiv c.val)
        (fun z => (((cycleLocalPolynomial σ c.val z.2.val).eval 1 : ℤ) : ℝ))
        (fun i => (((cycleLocalPolynomial σ c.val i).eval 1 : ℤ) : ℝ)) (fun _ => rfl),
      show (8 : ℝ)^Fintype.card ι = ∏ _i : ι, (8 : ℝ) by simp,
      show (30 : ℝ)^Fintype.card ι = ∏ _i : ι, (30 : ℝ) by simp,
      ← mul_div_assoc,← Finset.prod_mul_distrib,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [cycleLocalPolynomial_eval_one σ c.val c.property i]
    split <;> norm_num
  simp_rw [he] at h
  exact h.congr' (Eventually.of_forall fun m => (meanCanonicalRooted_eq_sum σ m).symm)

end OpenProblems.QEDE060.Rainbow
