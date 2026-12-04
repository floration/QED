import Solutions.QEDE060.OrientedMarkedConfigurations
import Solutions.QEDE060.DoubleSurgeryProbabilityTransfer
import Solutions.QEDE060.MarkedConditioning
import Solutions.QEDE060.TiltedCycleCells

/-!
# The marked colouring limit in the surgery model
-/

open Filter
open scoped Topology

namespace OpenProblems.QEDE060

open _root_.QEDE060 SurgeryExceptional OrientedMarked

private theorem uniformEventFraction_nonneg {α : Type*} (S : Set α) : 0 ≤ uniformEventFraction S := by
  unfold uniformEventFraction
  positivity

private theorem uniformEventFraction_le {m j : ℕ} {S : Set (Oriented (6*m) j)} {T : Set (Sample (6*m) j)}
    (h : ∀ s ∈ S, forgetOrientation s ∈ T) :
    uniformEventFraction S ≤ uniformEventFraction T *
      (((Nat.card (Sample (6*m) j) : ℝ) * (2 : ℝ)^j) / Nat.card (Oriented (6*m) j)) := by
  have hcard := ncard_le_sample_ncard h
  unfold uniformEventFraction
  calc
    _ ≤ ((T.ncard : ℝ) * (2 : ℝ)^j) / Nat.card (Oriented (6*m) j) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast hcard
    _ = _ := by
      by_cases hT : Nat.card (Sample (6*m) j) = 0
      · have hnone := Set.ncard_le_card T
        rw [hT] at hnone
        simp [Nat.eq_zero_of_le_zero hnone]
      · have hNZ : (Nat.card (Sample (6*m) j) : ℝ) ≠ 0 := by exact_mod_cast hT
        field_simp [hNZ]

private theorem tendsto_oriented_of_sample {j : ℕ}
    (S : ∀ m : ℕ, Set (Oriented (6*m) j)) (T : ∀ m : ℕ, Set (Sample (6*m) j))
    (h : ∀ m s, s ∈ S m → forgetOrientation s ∈ T m)
    (hT : Tendsto (fun m => uniformEventFraction (T m)) atTop (𝓝 0)) :
    Tendsto (fun m => uniformEventFraction (S m)) atTop (𝓝 0) := by
  have hm := hT.mul (tendsto_card_sample_div_oriented j)
  simp only [zero_mul] at hm
  exact squeeze_zero (fun m => uniformEventFraction_nonneg (S m)) (fun m => uniformEventFraction_le (h m)) hm

private def failureSample {m j : ℕ} (a b : Fin j → Fin 3) : Set (Sample (6*m) j) :=
  {z | z.1 ∈ simplePairings (6*m) ∧ MarkedConfiguration.markedCount a b z = 0}

private theorem tendsto_failureSample {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) {j : ℕ}
    (a b : Fin j → Fin 3) (hab : ∀ i, a i ≠ b i) :
    Tendsto (fun m => uniformEventFraction (failureSample (m := m) a b)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := MarkedConfiguration.tendsto_simple_marked_failure_of_cell_limits hcover a b hab
    cycleObservation tendsto_ordinaryCycle_cells tendsto_tiltedCycle_cells
  apply h.congr'
  refine .of_forall fun m => ?_
  calc
    _ = ((failureSample (m := m+1) a b).ncard : ℝ) / Fintype.card (Sample (6*(m+1)) j) :=
      MarkedConfiguration.experiment_probability_eq_fraction (Nat.succ_pos m)
        (fun z => z.1 ∈ simplePairings (6*(m+1)) ∧ MarkedConfiguration.markedCount a b z = 0)
    _ = _ := by
      change ((failureSample (m := m+1) a b).ncard : ℝ) / Fintype.card (Sample (6*(m+1)) j) =
        ((failureSample (m := m+1) a b).ncard : ℝ) / Nat.card (Sample (6*(m+1)) j)
      rw [Nat.card_eq_fintype_card]

private def fourPartner (i : Fin 4) : Fin 3 := surgeryMarkedPartner ((finProdFinEquiv.symm i : Fin 2 × Fin 2).1)

private def eightPartner (i : Fin 8) : Fin 3 :=
  fourPartner ((finProdFinEquiv.symm i : Fin 2 × Fin 4).2)

private theorem fourPartner_ne (i : Fin 4) : 0 ≠ fourPartner i := by
  unfold fourPartner surgeryMarkedPartner
  split <;> decide

private theorem eightPartner_ne (i : Fin 8) : 0 ≠ eightPartner i := fourPartner_ne _

private def colouringOfRainbow {m : ℕ} {p : Pairing (6*m)} {G : SimpleGraph (Fin (6*m))}
    (hG : p.Realizes G) (c : p.balancedRainbowColourings) : G.Coloring (Fin 3) :=
  .mk c.val (fun {u v} huv => by
    obtain ⟨i, hi⟩ := (hG.bijective u).surjective ⟨v,huv⟩
    have hp : (p.partner (u,i)).1 = v := congrArg Subtype.val hi
    have hc := c.property.1.1 (u,i)
    rwa [hp] at hc)

private theorem hasColours_of_endpoints {n : ℕ} {G : SimpleGraph (Fin n)} (a : Fin 4 × Bool ↪ Stub n)
    (c : G.Coloring (Fin 3)) (h : ∀ i,
      (c (a (i,false)).1 = 0 ∧ c (a (i,true)).1 = fourPartner i) ∨
      (c (a (i,true)).1 = 0 ∧ c (a (i,false)).1 = fourPartner i)) : (configurationMarks a).HasColours c := by
  intro i j
  change (c (a (finProdFinEquiv (i,j),false)).1 = 0 ∧ c (a (finProdFinEquiv (i,j),true)).1 = surgeryMarkedPartner i) ∨
    (c (a (finProdFinEquiv (i,j),true)).1 = 0 ∧ c (a (finProdFinEquiv (i,j),false)).1 = surgeryMarkedPartner i)
  simpa only [fourPartner, Equiv.symm_apply_apply] using h (finProdFinEquiv (i,j))

private theorem fourMarked_failure_subset {m : ℕ} (s : FourMarkedConfigurations (6*m)) (hs : s ∈ badFourMarked (6*m)) :
    forgetOrientation (j := 4) s ∈ failureSample (fun _ => 0) fourPartner := by
  rcases hs with ⟨_,hs,hn⟩
  let z := forgetOrientation (j := 4) s
  have hz : z.1 ∈ simplePairings (6*m) := by simpa [z] using hs
  refine ⟨hz, ?_⟩
  by_contra hc
  obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (show (MarkedConfiguration.markedRainbow (fun _ => 0) fourPartner z).ncard ≠ 0 from hc)
  obtain ⟨G, _, hG⟩ := hz
  let C := colouringOfRainbow ((z.1.simpleGraph_eq_some_iff G).mp hG) v
  have hCol : (configurationMarks s.1).HasColours C := by
    apply hasColours_of_endpoints
    intro i
    exact (edgeHasType_iff s i v.val 0 (fourPartner i)).mp ((show ∀ i, _ from hv) i)
  have heq : z.1 = s.2.val := forgetOrientation_pairing s
  refine hn ⟨G, (s.2.val.simpleGraph_eq_some_iff G).mp (heq ▸ hG), ?_⟩
  exact ⟨C,hCol⟩

/-- The probability of failure of the four prescribed edge types tends to zero. -/
theorem tendsto_badFourMarked_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) :
    Tendsto (fun m => uniformEventFraction (badFourMarked (6*m))) atTop (𝓝 0) :=
  tendsto_oriented_of_sample (fun m => badFourMarked (6*m)) (fun _ => failureSample (fun _ => 0) fourPartner)
    (fun _ => fourMarked_failure_subset) (tendsto_failureSample hcover _ _ fourPartner_ne)

private def fullMarkedEquiv (n : ℕ) : DoubleSurgery.FullMarkedConfigurations n ≃ Oriented n 8 :=
  Equiv.sigmaCongrRight fun _ => (Pairing.equivPerfect n).symm.subtypeEquiv (fun _ => Iff.rfl)

private theorem uniformEventFraction_pullback {α β : Type*} (e : α ≃ β) (S : Set β) :
    uniformEventFraction (e ⁻¹' S) = uniformEventFraction S := by
  have h : (e ⁻¹' S).ncard = S.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [uniformEventFraction, uniformEventFraction, h, Nat.card_congr e]

private theorem eightMarked_failure_subset {m : ℕ} (s : DoubleSurgery.FullMarkedConfigurations (6*m))
    (hs : s ∈ DoubleSurgery.badFullMarked (6*m)) :
    forgetOrientation (fullMarkedEquiv (6*m) s) ∈ failureSample (fun _ => 0) eightPartner := by
  rcases hs with ⟨_,hs,hn⟩
  let t := fullMarkedEquiv (6*m) s
  let z := forgetOrientation t
  have heq : z.1 = DoubleSurgery.originalPairing s := forgetOrientation_pairing t
  have hz : z.1 ∈ simplePairings (6*m) := heq.symm ▸ hs
  refine ⟨hz, ?_⟩
  by_contra hc
  obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (show
    (MarkedConfiguration.markedRainbow (fun _ => 0) eightPartner z).ncard ≠ 0 from hc)
  obtain ⟨G, _, hG⟩ := hz
  let C := colouringOfRainbow ((z.1.simpleGraph_eq_some_iff G).mp hG) v
  have hCol (i : Fin 2) : (configurationMarks (DoubleSurgery.groupLabels s.1 i)).HasColours C := by
    apply hasColours_of_endpoints
    intro j
    have hj := (edgeHasType_iff t (finProdFinEquiv (i,j)) v.val 0
      (eightPartner (finProdFinEquiv (i,j)))).mp (hv (finProdFinEquiv (i,j)))
    change (v.val (s.1 (finProdFinEquiv (i,j),false)).1 = 0 ∧
          v.val (s.1 (finProdFinEquiv (i,j),true)).1 = eightPartner (finProdFinEquiv (i,j))) ∨
        (v.val (s.1 (finProdFinEquiv (i,j),true)).1 = 0 ∧
          v.val (s.1 (finProdFinEquiv (i,j),false)).1 = eightPartner (finProdFinEquiv (i,j))) at hj
    change (v.val (s.1 (finProdFinEquiv (i,j),false)).1 = 0 ∧
          v.val (s.1 (finProdFinEquiv (i,j),true)).1 = fourPartner j) ∨
        (v.val (s.1 (finProdFinEquiv (i,j),true)).1 = 0 ∧
          v.val (s.1 (finProdFinEquiv (i,j),false)).1 = fourPartner j)
    simpa only [eightPartner, Equiv.symm_apply_apply] using hj
  exact hn ⟨G, ((DoubleSurgery.originalPairing s).simpleGraph_eq_some_iff G).mp (heq ▸ hG), C, hCol⟩

/-- The probability of failure of the eight prescribed edge types tends to zero. -/
theorem tendsto_badEightMarked_of_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) :
    Tendsto (fun m => uniformEventFraction (DoubleSurgery.badFullMarked (6*m))) atTop (𝓝 0) := by
  let S (m : ℕ) := (fullMarkedEquiv (6*m)).symm ⁻¹' DoubleSurgery.badFullMarked (6*m)
  have h := tendsto_oriented_of_sample S (fun _ => failureSample (fun _ => 0) eightPartner) (fun m t ht => by
    have he := eightMarked_failure_subset ((fullMarkedEquiv (6*m)).symm t) ht
    rwa [(fullMarkedEquiv (6*m)).apply_symm_apply] at he) (tendsto_failureSample hcover _ _ eightPartner_ne)
  simpa only [S, uniformEventFraction_pullback] using h

end OpenProblems.QEDE060
