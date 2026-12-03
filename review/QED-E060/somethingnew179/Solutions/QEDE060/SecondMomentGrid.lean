import Solutions.QEDE060.AdmissibleLatticeHistogram
import Solutions.QEDE060.SpectralChartTaylor

/-!
# The centered integer grid near the uniform spectrum
-/

open Finset
open QEDE060.DiscreteLaplace QEDE060.SpectralLattice

namespace QEDE060.DoubleRainbow

noncomputable def momentOrder (m : ℕ) : ℝ := (6 * m : ℕ)

noncomputable def momentScale (m : ℕ) : ℝ := Real.sqrt (momentOrder m)

noncomputable def momentShift (m : ℕ) (i : Fin 301) : ℝ := momentOrder m * uniformFree i

noncomputable def centeredFreePoint (m : ℕ) (k : Fin 301 → ℤ) : Fin 301 → ℝ :=
  (fun i => (k i : ℝ) / momentOrder m) - uniformFree

theorem momentOrder_pos {m : ℕ} (hm : 0 < m) : 0 < momentOrder m := by
  unfold momentOrder
  exact_mod_cast Nat.mul_pos (by decide : 0 < 6) hm

theorem momentScale_pos {m : ℕ} (hm : 0 < m) : 0 < momentScale m :=
  Real.sqrt_pos.2 (momentOrder_pos hm)

theorem momentScale_sq (m : ℕ) : momentScale m ^ 2 = momentOrder m :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem displacement_eq_centeredFreePoint {m : ℕ} (hm : 0 < m) (k : Fin 301 → ℤ) :
    displacement (momentScale m) (momentShift m) k = centeredFreePoint m k := by
  funext i
  rw [displacement_apply]
  unfold LatticeRiemann.latticePoint
  rw [div_div, ← pow_two, momentScale_sq]
  change ((k i : ℝ) - momentOrder m * uniformFree i) / momentOrder m =
    (k i : ℝ) / momentOrder m - uniformFree i
  rw [sub_div, mul_div_cancel_left₀ _ (momentOrder_pos hm).ne']

noncomputable def momentLatticeBox (m : ℕ) (r : ℝ) : Finset (Fin 301 → ℤ) :=
  latticeBox (momentScale m) (momentShift m) r

theorem mem_momentLatticeBox {m : ℕ} (hm : 0 < m) (r : ℝ) (k : Fin 301 → ℤ) :
    k ∈ momentLatticeBox m r ↔ ∀ i, |centeredFreePoint m k i| ≤ r := by
  rw [momentLatticeBox, mem_latticeBox (momentScale_pos hm), displacement_eq_centeredFreePoint hm]

def SpectralBoxPositive (r : ℝ) : Prop :=
  ∀ y : Fin 301 → ℝ, (∀ i, |y i| ≤ r) →
    ∀ p s, (1 / 16200 : ℝ) ≤ (uniformSpectralArray + spectralDirection y) p s

theorem exists_spectralBoxPositive : ∃ r : ℝ, 0 < r ∧ SpectralBoxPositive r := by
  obtain ⟨r, hr, hbox⟩ := spectralDirection_relative_box (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨r, hr, fun y hy p s => ?_⟩
  have hw : (1 : ℝ) ≤ factorSpectrumWeight s := by
    change (1 : ℝ) ≤ (spectrumWeight s : ℝ)
    exact_mod_cast spectrumWeight_pos s
  have hd : (1 / 8100 : ℝ) ≤ uniformSpectralArray p s := by
    change (1 / 8100 : ℝ) ≤ (1 / 9 : ℝ) * (factorSpectrumWeight s / 900)
    linarith only [hw]
  change (1 / 16200 : ℝ) ≤ uniformSpectralArray p s + spectralDirection y p s
  linarith only [hd, (abs_le.mp ((hbox y hy).1 p s)).1]

theorem spectralBoxPositive_mono {r R : ℝ} (h : SpectralBoxPositive R) (hle : r ≤ R) :
    SpectralBoxPositive r := fun y hy => h y (fun i => (hy i).trans hle)

private theorem free_of_box {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) : ∀ c, 0 ≤ complete (SpectralLattice.target m) k c := by
  have hbox := (mem_momentLatticeBox hm r k).mp hk
  have he : uniformFree + centeredFreePoint m k = fun i => (k i : ℝ) / (6 * m) := by
    change uniformFree + ((fun i => (k i : ℝ) / momentOrder m) - uniformFree) = _
    simp only [sub_add_cancel, add_comm uniformFree, momentOrder, Nat.cast_mul, Nat.cast_ofNat]
  intro c
  have hp := hpos _ hbox (columnLabel c).1 (columnLabel c).2
  rw [← densityCoordinates_shift, he] at hp
  simp only [unflatten, Prod.eta, Equiv.symm_apply_apply, densityCoordinates_grid m hm] at hp
  have h := (le_div_iff₀ (by positivity : 0 < (6 : ℝ) * m)).mp
    ((by norm_num : (0 : ℝ) ≤ 1 / 16200).trans hp)
  simp only [zero_mul] at h
  exact_mod_cast h

noncomputable def histogramOfWindow {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) : AdmissibleHistogram m :=
  (histogramFreeEquiv m).symm ⟨k, free_of_box hm hpos hk⟩

theorem histogramOfWindow_normalized {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r)
    {k : Fin 301 → ℤ} (hk : k ∈ momentLatticeBox m r) :
    normalizedSpectralHistogram (histogramOfWindow hm hpos hk).val =
      uniformSpectralArray + spectralDirection (centeredFreePoint m k) := by
  unfold histogramOfWindow
  rw [normalizedSpectralHistogram_freeChart hm]
  simp only [centeredFreePoint, momentOrder, Nat.cast_mul, Nat.cast_ofNat]

def HistogramInWindow {m : ℕ} (r : ℝ) (h : AdmissibleHistogram m) : Prop :=
  ∀ i, |centeredFreePoint m ((histogramFreeEquiv m) h).val i| ≤ r

noncomputable def histogramWindowEquiv {m : ℕ} (hm : 0 < m) {r : ℝ} (hpos : SpectralBoxPositive r) :
    (momentLatticeBox m r : Type) ≃ {h : AdmissibleHistogram m // HistogramInWindow r h} where
  toFun k := ⟨histogramOfWindow hm hpos k.property, by
    unfold HistogramInWindow histogramOfWindow
    rw [Equiv.apply_symm_apply]
    exact (mem_momentLatticeBox hm r k.val).mp k.property⟩
  invFun h := ⟨((histogramFreeEquiv m) h.val).val, (mem_momentLatticeBox hm r _).mpr h.property⟩
  left_inv k := Subtype.ext (by simp [histogramOfWindow])
  right_inv h := Subtype.ext (by simp [histogramOfWindow])

theorem not_histogramInWindow_far {m : ℕ} {r : ℝ} {h : AdmissibleHistogram m}
    (hout : ¬ HistogramInWindow r h) :
    ∃ p s, r ≤ |normalizedSpectralHistogram h.val p s - uniformSpectralArray p s| := by
  unfold HistogramInWindow at hout
  obtain ⟨i, hi⟩ := not_forall.mp hout
  refine ⟨(columnLabel (freeColumn i)).1, (columnLabel (freeColumn i)).2, ?_⟩
  exact le_of_not_ge hi

end QEDE060.DoubleRainbow
