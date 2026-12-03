import Solutions.QEDE060.SpectralHessianBorder

/-!
# The Gram matrix of the spectral Hessian border

The spectrum sums factor into five local moments at each of the nine
colour pairs. The finite arithmetic compares the result to the integer
matrix used in the determinant certificate.
-/

open Matrix

namespace QEDE060.SpectralHessianBorder

open SpectralLattice UniformHessian

/-- The oriented edge mass read at the lower end of an undirected edge. -/
def lowerEndpointCoefficient (e : Fin 18) (c : Column) : ℤ :=
  if (edge e).1 = vertex c then
    ∑ i : Fin 4, if incident (vertex c) i = e then (SpectrumData.coord i (spectrum c) : ℤ) else 0
  else 0

def lowerEndpointMatrix : Matrix (Fin 18) Column ℤ := lowerEndpointCoefficient

def borderRow (r : BorderIndex) (c : Column) : ℤ :=
  if h : r.val < 23 then reducedMatrix ⟨r.val, h⟩ c
  else lowerEndpointCoefficient ⟨r.val - 23, by omega⟩ c

def spectrumWeight (c : Column) : ℤ := (SpectrumData.weight (spectrum c) : ℤ)

def borderDiagonal (r : BorderIndex) : ℤ :=
  if 23 ≤ r.val then 1125 else 0

/-- The small integral Schur complement of the diagonal spectral weights. -/
def gramBorder : Matrix BorderIndex BorderIndex ℤ := fun r q =>
  Matrix.diagonal borderDiagonal r q - ∑ c, borderRow r c * spectrumWeight c * borderRow q c

private def localConstant (r : BorderIndex) (v : Fin 9) : ℤ :=
  if r.val < 3 then (if v.val / 3 = r.val then 1 else 0)
  else if r.val < 5 then (if v.val % 3 = r.val - 3 then 1 else 0)
  else 0

private def localSlot (r : BorderIndex) (v : Fin 9) (i : Fin 4) : ℤ :=
  let e := incident v i
  if r.val < 5 then 0
  else if r.val < 22 then
    if e.val = r.val - 5 then (if (edge e).1 = v then 1 else -1) else 0
  else if r.val < 23 then
    if (edge e).2 = v then 1 else 0
  else if e.val = r.val - 23 ∧ (edge e).1 = v then 1 else 0

private def localCoefficient (r : BorderIndex) (v : Fin 9) : Fin 5 → ℤ :=
  Fin.cases (localConstant r v) (localSlot r v)

private def sampleColumn (s : Fin 36) : Column := labelEquiv (0, s)

private def localFeature (s : Fin 36) : Fin 5 → ℤ :=
  Fin.cases 1 (fun i => (SpectrumData.coord i (spectrum (sampleColumn s)) : ℤ))

private theorem vertex_pair (v : Fin 9) (s : Fin 36) : vertex (labelEquiv (v, s)) = v := by
  simp [vertex]

private theorem spectrum_pair (v : Fin 9) (s : Fin 36) :
    spectrum (labelEquiv (v, s)) = spectrum (sampleColumn s) := by
  simp [spectrum, sampleColumn]

private theorem row_local (r : BorderIndex) (v : Fin 9) (s : Fin 36) :
    borderRow r (labelEquiv (v, s)) =
      ∑ i, localCoefficient r v i * localFeature s i := by
  rw [Fin.sum_univ_succ]
  simp only [localCoefficient, localFeature, Fin.cases_zero,
    Fin.cases_succ, mul_one, borderRow, reducedMatrix, leftCoefficient, rightCoefficient,
    reciprocalCoefficient, upperCoefficient, lowerEndpointCoefficient, vertex_pair, spectrum_pair,
    localConstant, localSlot]
  by_cases h3 : r.val < 3
  · have h5 : r.val < 5 := by omega
    have h23 : r.val < 23 := by omega
    simp [h3, h5, h23]
  by_cases h5 : r.val < 5
  · have h23 : r.val < 23 := by omega
    simp [h3, h5, h23]
  by_cases h22 : r.val < 22
  · have h23 : r.val < 23 := by omega
    simp only [h3, h5, h22, h23, ↓reduceIte, ↓reduceDIte, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : incident v i = (⟨r.val - 5, by omega⟩ : Fin 18)
    · rw [he]
      simp
    · have he' : (incident v i).val ≠ r.val - 5 := by
        intro h
        exact he (Fin.ext h)
      simp [he, he']
  by_cases h23 : r.val < 23
  · simp only [h3, h5, h22, h23, ↓reduceIte, ↓reduceDIte, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  simp only [h3, h5, h22, h23, ↓reduceIte, ↓reduceDIte, zero_add]
  by_cases hlow : (edge (⟨r.val - 23, by omega⟩ : Fin 18)).1 = v
  · simp only [hlow, if_true]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : incident v i = (⟨r.val - 23, by omega⟩ : Fin 18)
    · rw [he]
      simp [hlow]
    · have he' : (incident v i).val ≠ r.val - 23 := by
        intro h
        exact he (Fin.ext h)
      simp [he, he']
  · simp only [hlow, if_false]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : ¬((incident v i).val = r.val - 23 ∧ (edge (incident v i)).1 = v) := by
      rintro ⟨he, h⟩
      exact hlow ((Fin.ext he : incident v i = ⟨r.val - 23, by omega⟩) ▸ h)
    simp [hi]

private def moments : Fin 5 → Fin 5 → ℤ := ![
  ![900, 1125, 1125, 1125, 1125],
  ![1125, 2105, 1120, 1120, 1280],
  ![1125, 1120, 2105, 1280, 1120],
  ![1125, 1120, 1280, 2105, 1120],
  ![1125, 1280, 1120, 1120, 2105]]

set_option maxHeartbeats 1500000 in
private theorem moments_correct : ∀ i j : Fin 5,
    (∑ s : Fin 36, localFeature s i * spectrumWeight (sampleColumn s) * localFeature s j) =
      moments i j := by
  decide +kernel

/-- Evaluate via the local moment matrix, skipping zero coefficients. -/
private def localGram (r q : BorderIndex) (v : Fin 9) : ℤ :=
  ∑ i, if localCoefficient r v i = 0 then 0 else
    ∑ j, if localCoefficient q v j = 0 then 0 else
      localCoefficient r v i * moments i j * localCoefficient q v j

private theorem localGram_expanded (r q : BorderIndex) (v : Fin 9) :
    localGram r q v = ∑ i, ∑ j, localCoefficient r v i * moments i j * localCoefficient q v j := by
  unfold localGram
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : localCoefficient r v i = 0
  · simp [hi]
  · simp only [hi, if_false]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : localCoefficient q v j = 0 <;> simp [hj]

private theorem localGram_by_spectra (r q : BorderIndex) (v : Fin 9) :
    (∑ s : Fin 36, borderRow r (labelEquiv (v, s)) * spectrumWeight (labelEquiv (v, s)) *
      borderRow q (labelEquiv (v, s))) = localGram r q v := by
  rw [localGram_expanded]
  simp_rw [row_local, spectrumWeight, spectrum_pair, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← moments_correct i j, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  unfold spectrumWeight
  ring

private def factoredGramBorder (r q : BorderIndex) : ℤ :=
  Matrix.diagonal borderDiagonal r q - ∑ v, localGram r q v

private theorem gramBorder_factored (r q : BorderIndex) :
    gramBorder r q = factoredGramBorder r q := by
  unfold gramBorder factoredGramBorder
  rw [← labelEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [localGram_by_spectra]

private def gramChecks : Bool :=
  (List.finRange 41).all fun r => (List.finRange 41).all fun q =>
    decide ((factoredGramBorder r q : ℤ) = numericBorder r q)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem gramChecks_true : gramChecks = true := by
  decide +kernel

private theorem factoredGramBorder_numeric (r q : BorderIndex) :
    factoredGramBorder r q = numericBorder r q := by
  have hr := List.all_eq_true.mp gramChecks_true r (List.mem_finRange r)
  exact of_decide_eq_true (List.all_eq_true.mp hr q (List.mem_finRange q))

theorem gramBorder_eq_numeric :
    (gramBorder : Matrix BorderIndex BorderIndex ℤ) = numericBorder :=
  funext fun r => funext fun q => (gramBorder_factored r q).trans (factoredGramBorder_numeric r q)

theorem gramBorder_det : (gramBorder : Matrix BorderIndex BorderIndex ℤ).det = determinantValue := by
  rw [gramBorder_eq_numeric, numericBorder_det]

end QEDE060.SpectralHessianBorder
