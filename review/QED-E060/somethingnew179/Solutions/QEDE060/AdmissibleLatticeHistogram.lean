import Solutions.QEDE060.LatticeHistogram

/-!
# The 301 free integer coordinates of an admissible histogram
-/

open Finset
open QEDE060.DoubleRainbow

namespace QEDE060.SpectralLattice

abbrev AdmissibleHistogram (m : ℕ) :=
  {h : JointHistogram m // histogramHasBalancedMargins h ∧ histogramReciprocal h}

abbrev NonnegativeSolutions (m : ℕ) :=
  {x : Column → ℤ // RawConstraints m x ∧ ∀ c, 0 ≤ x c}

noncomputable def histogramVector {m : ℕ} (h : JointHistogram m) (c : Column) : ℤ :=
  histogramCount h (columnLabel c)

theorem cast_realRawConstraints_iff (m : ℤ) (x : Column → ℤ) :
    RealRawConstraints (m : ℝ) (fun c => (x c : ℝ)) ↔ RawConstraints m x := by
  have htwo : (2 : ℝ) * (m : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; ring
  have hzero (z : ℤ) : (z : ℝ) = 0 ↔ z = 0 := by exact_mod_cast (Iff.rfl : z = 0 ↔ z = 0)
  simp only [RealRawConstraints, RawConstraints, realLeftMass, realRightMass, realReciprocalMass,
    leftMass, rightMass, reciprocalMass, htwo, ← Int.cast_mul, ← Int.cast_sum, hzero, Int.cast_inj]

private theorem histogramVector_unflatten {m : ℕ} (h : JointHistogram m) (p : ColourPair) (s : FactorSpectrum) :
    unflatten (fun c => (histogramVector h c : ℝ)) p s = (histogramCount h (p, s) : ℝ) := by
  simp [unflatten, histogramVector]

private theorem histogramVector_edgeMass {m : ℕ} (h : JointHistogram m) (p q : ColourPair) :
    spectralEdgeMass (unflatten (fun c => (histogramVector h c : ℝ))) p q = (histogramEdgeMass h p q : ℝ) := by
  by_cases ha : tangentAdjacent p q
  · rw [spectralEdgeMass, if_pos ha, histogramEdgeMass_coords ha]
    simp only [factorEdgeMass, histogramVector_unflatten, Nat.cast_sum, Nat.cast_mul]
  · simp [spectralEdgeMass, histogramEdgeMass, ha]

private theorem histogramVector_left {m : ℕ} (h : JointHistogram m) (i : Fin 3) :
    realLeftMass (fun c => (histogramVector h c : ℝ)) i =
      ↑(∑ l : JointLabel, if l.1.1 = i then histogramCount h l else 0 : ℕ) := by
  unfold realLeftMass
  simp_rw [leftCoefficient_as_indicator]
  rw [sum_columns (fun c => (histogramVector h c : ℝ)) (fun l => if l.1.1 = i then 1 else 0), Nat.cast_sum]
  apply sum_congr rfl
  rintro ⟨p, s⟩ _
  rw [histogramVector_unflatten]
  split_ifs <;> simp

private theorem histogramVector_right {m : ℕ} (h : JointHistogram m) (j : Fin 3) :
    realRightMass (fun c => (histogramVector h c : ℝ)) j =
      ↑(∑ l : JointLabel, if l.1.2 = j then histogramCount h l else 0 : ℕ) := by
  unfold realRightMass
  simp_rw [rightCoefficient_as_indicator]
  rw [sum_columns (fun c => (histogramVector h c : ℝ)) (fun l => if l.1.2 = j then 1 else 0), Nat.cast_sum]
  apply sum_congr rfl
  rintro ⟨p, s⟩ _
  rw [histogramVector_unflatten]
  split_ifs <;> simp

theorem histogramVector_raw_iff {m : ℕ} (h : JointHistogram m) :
    RawConstraints (m : ℤ) (histogramVector h) ↔ histogramHasBalancedMargins h ∧ histogramReciprocal h := by
  rw [← cast_realRawConstraints_iff]
  unfold RealRawConstraints histogramHasBalancedMargins histogramReciprocal
  simp_rw [histogramVector_left, histogramVector_right, realReciprocalMass_zero_iff, histogramVector_edgeMass]
  have htwo : (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
  simp only [Int.cast_natCast, htwo, Nat.cast_inj, and_assoc]

private theorem nonnegativeSolutions_sum {m : ℕ} (x : NonnegativeSolutions m) : ∑ c, x.val c = (6 * m : ℕ) := by
  rw [← leftMass_sum]
  simp only [x.property.1.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast
  ring

private noncomputable def histogramOfSolution {m : ℕ} (x : NonnegativeSolutions m) : JointHistogram m := by
  let d (l : JointLabel) := Int.toNat (x.val (columnLabel.symm l))
  have hcast (l : JointLabel) : (d l : ℤ) = x.val (columnLabel.symm l) := Int.toNat_of_nonneg (x.property.2 _)
  have hN (l : JointLabel) : d l ≤ 6 * m := by
    have h : x.val (columnLabel.symm l) ≤ ∑ c, x.val c :=
      single_le_sum (fun c _ => x.property.2 c) (mem_univ _)
    rw [nonnegativeSolutions_sum x, ← hcast l] at h
    exact_mod_cast h
  have htotal : ∑ l, d l = 6 * m := by
    have hZ : (↑(∑ l, d l : ℕ) : ℤ) = (6 * m : ℕ) := by
      rw [Nat.cast_sum]
      simp_rw [hcast]
      rw [columnLabel.symm.sum_comp x.val, nonnegativeSolutions_sum x]
    exact_mod_cast hZ
  exact ⟨fun l => ⟨d l, by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (hN l)⟩,
    htotal.trans (Fintype.card_fin _).symm⟩

private theorem histogramOfSolution_vector {m : ℕ} (x : NonnegativeSolutions m) :
    histogramVector (histogramOfSolution x) = x.val := by
  funext c
  change ((Int.toNat (x.val (columnLabel.symm (columnLabel c))) : ℕ) : ℤ) = _
  rw [Equiv.symm_apply_apply, Int.toNat_of_nonneg (x.property.2 c)]

/-- Positive and zero count tables are exactly the nonnegative lattice solutions. -/
noncomputable def histogramSolutionEquiv (m : ℕ) : AdmissibleHistogram m ≃ NonnegativeSolutions m where
  toFun h := ⟨histogramVector h.val, (histogramVector_raw_iff h.val).mpr h.property, fun _ => Int.natCast_nonneg _⟩
  invFun x := ⟨histogramOfSolution x, (histogramVector_raw_iff _).mp
    (histogramOfSolution_vector x ▸ x.property.1)⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    apply Fin.ext
    change (↑(histogramCount h.val (columnLabel (columnLabel.symm l))) : ℤ).toNat = histogramCount h.val l
    simp
  right_inv x := Subtype.ext (histogramOfSolution_vector x)

abbrev AdmissibleFree (m : ℕ) :=
  {f : Fin 301 → ℤ // ∀ c, 0 ≤ complete (target m) f c}

private noncomputable def nonnegativeSolutionFreeEquiv (m : ℕ) : NonnegativeSolutions m ≃ AdmissibleFree m where
  toFun x := ⟨x.val ∘ freeColumn, fun c => by
    rw [complete_unique ((reduced_iff_raw _ _).mpr x.property.1)]
    exact x.property.2 c⟩
  invFun f := ⟨complete (target m) f.val, (reduced_iff_raw _ _).mp (complete_solves _ _), f.property⟩
  left_inv x := Subtype.ext (complete_unique ((reduced_iff_raw _ _).mpr x.property.1))
  right_inv f := Subtype.ext (funext (complete_free _ f.val))

noncomputable def histogramFreeEquiv (m : ℕ) : AdmissibleHistogram m ≃ AdmissibleFree m :=
  (histogramSolutionEquiv m).trans (nonnegativeSolutionFreeEquiv m)

theorem histogramFreeEquiv_inverse_vector {m : ℕ} (f : AdmissibleFree m) :
    histogramVector ((histogramFreeEquiv m).symm f).val = complete (target m) f.val :=
  histogramOfSolution_vector _

theorem normalizedSpectralHistogram_freeChart {m : ℕ} (hm : 0 < m) (f : AdmissibleFree m) :
    normalizedSpectralHistogram ((histogramFreeEquiv m).symm f).val =
      uniformSpectralArray + spectralDirection ((fun i => (f.val i : ℝ) / (6 * (m : ℝ))) - uniformFree) := by
  rw [← densityCoordinates_shift]
  have hf : uniformFree + ((fun i => (f.val i : ℝ) / (6 * (m : ℝ))) - uniformFree) =
      fun i => (f.val i : ℝ) / (6 * (m : ℝ)) := by abel
  rw [hf]
  funext p s
  unfold unflatten
  rw [densityCoordinates_grid m hm f.val, ← histogramFreeEquiv_inverse_vector f]
  simp only [histogramVector, Equiv.apply_symm_apply, Int.cast_natCast, normalizedSpectralHistogram,
    Nat.cast_mul, Nat.cast_ofNat]

end QEDE060.SpectralLattice
