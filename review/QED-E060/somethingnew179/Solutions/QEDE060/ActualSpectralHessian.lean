import Mathlib.LinearAlgebra.Matrix.PosDef
import Solutions.QEDE060.LatticeHistogram
import Solutions.QEDE060.SpectralHessianDeterminant

/-!
# The real matrix of the spectral Taylor quadratic

The rational determinant calculation uses a matrix in the free-coordinate
chart. Its real scalar extension represents the negative Hessian used in
the spectral Taylor estimate.
-/

open Matrix
open QEDE060.UniformHessian

namespace QEDE060.ActualSpectralHessian

open SpectralLattice SpectralHessianBorder SpectralHessianDeterminant

/-- The positive quadratic matrix for the Gaussian approximation. -/
noncomputable def H : Matrix (Fin 301) (Fin 301) ℝ :=
  (-restrictedHessian).map (Rat.castHom ℝ)

private noncomputable def edgeMatrix : Matrix (Fin 18) Column ℝ :=
  castMatrix ℝ lowerEndpointMatrix

private noncomputable def entropyMatrix : Matrix Column Column ℝ :=
  diagonal fun c => 8100 / (SpectralHessianBorder.spectrumWeight c : ℝ)

private noncomputable def ambient : Matrix Column Column ℝ :=
  entropyMatrix - (36 / 5 : ℝ) • (edgeMatrixᵀ * edgeMatrix)

private theorem map_castMatrix {a b : Type*} (M : Matrix a b ℤ) :
    (castMatrix ℚ M).map (Rat.castHom ℝ) = castMatrix ℝ M := by
  ext i j
  simp [castMatrix_apply]

private theorem map_negativeHessian :
    negativeHessian.map (Rat.castHom ℝ) = ambient := by
  rw [negativeHessian_components, ambient]
  rw [Matrix.map_sub _ (map_sub (Rat.castHom ℝ)), Matrix.map_smul' _ _ _ (map_mul (Rat.castHom ℝ)),
    Matrix.map_mul (f := Rat.castHom ℝ), Matrix.transpose_map, map_castMatrix]
  have hdiag :
      (diagonal (fun c => (8100 : ℚ) / (SpectralHessianBorder.spectrumWeight c : ℚ))).map (Rat.castHom ℝ) =
        entropyMatrix := by
    ext i j
    simp [entropyMatrix, Matrix.diagonal_apply]
    split_ifs <;> norm_num
  rw [hdiag]
  norm_num [edgeMatrix]

private theorem H_eq :
    H = (castMatrix ℝ tangentMatrix)ᵀ * ambient * castMatrix ℝ tangentMatrix := by
  rw [H, neg_restrictedHessian, Matrix.map_mul (f := Rat.castHom ℝ),
    Matrix.map_mul (f := Rat.castHom ℝ), Matrix.transpose_map, map_castMatrix,
    map_negativeHessian]

private theorem firstEndpoint_slot : ∀ (e : Fin 18) (i : Fin 4),
    incident (edge e).1 i = e ↔
      i = tangentSlot (edgeColourPair e).1 (edgeColourPair e).2 := by
  decide +kernel

private theorem lowerEndpointCoefficient_matches (e : Fin 18) (c : Column) :
    (lowerEndpointCoefficient e c : ℝ) =
      if (columnLabel c).1 = (edgeColourPair e).1 then
        (spectrumCount (columnLabel c).2 (tangentSlot (edgeColourPair e).1 (edgeColourPair e).2) : ℝ)
      else 0 := by
  simp only [lowerEndpointCoefficient, columnLabel_colour, edgeColourPair, spectrumCount,
    columnLabel_spectrum]
  have he : decodeColourPair (vertex c) = decodeColourPair (edge e).1 ↔ vertex c = (edge e).1 :=
    colourPairEquiv.symm.injective.eq_iff
  by_cases hv : vertex c = (edge e).1
  · simp only [hv, if_true, firstEndpoint_slot, Finset.sum_ite_eq', Finset.mem_univ, Int.cast_natCast, edgeColourPair]
  · simp [he, hv, Ne.symm hv]

private theorem edgeMatrix_mulVec (x : Column → ℝ) (e : Fin 18) :
    (edgeMatrix *ᵥ x) e = edgeVector (unflatten x) e := by
  let p := (edgeColourPair e).1
  let q := (edgeColourPair e).2
  have hpq : tangentAdjacent p q := edgeColourPair_adjacent e
  change (∑ c, (lowerEndpointCoefficient e c : ℝ) * x c) = spectralEdgeMass (unflatten x) p q
  simp only [lowerEndpointCoefficient_matches, spectralEdgeMass, if_pos hpq]
  have hsum := columnLabel.sum_comp
    (fun l : DoubleRainbow.JointLabel =>
      (if l.1 = p then (spectrumCount l.2 (tangentSlot p q) : ℝ) else 0) * unflatten x l.1 l.2)
  change (∑ c, (if (columnLabel c).1 = p then
      (spectrumCount (columnLabel c).2 (tangentSlot p q) : ℝ) else 0) * x c) =
    factorEdgeMass (unflatten x p) (tangentSlot p q)
  have hc (c : Column) : unflatten x (columnLabel c).1 (columnLabel c).2 = x c := by
    simp [unflatten]
  simp only [hc] at hsum
  rw [hsum, Fintype.sum_prod_type]
  have hh (r : ColourPair) :
      (∑ s, (if r = p then (spectrumCount s (tangentSlot p q) : ℝ) else 0) *
        unflatten x r s) =
      if r = p then factorEdgeMass (unflatten x r) (tangentSlot p q) else 0 := by
    by_cases hr : r = p <;> simp [hr, factorEdgeMass, mul_comm]
  simp_rw [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private def incidenceIndex (vi : Fin 9 × Fin 4) : Fin 18 × Bool :=
  let e := incident vi.1 vi.2
  (e, decide ((edge e).1 = vi.1))

private theorem incidenceIndex_bijective : Function.Bijective incidenceIndex := by
  decide +kernel

private noncomputable def incidenceEquiv : Fin 9 × Fin 4 ≃ Fin 18 × Bool :=
  Equiv.ofBijective incidenceIndex incidenceIndex_bijective

private theorem sum_incidence (u : Fin 18 → ℝ) :
    (∑ v : Fin 9, ∑ i : Fin 4, u (incident v i)) = 2 * ∑ e, u e := by
  have h := incidenceEquiv.sum_comp (fun eb : Fin 18 × Bool => u eb.1)
  change (∑ vi : Fin 9 × Fin 4, u (incident vi.1 vi.2)) = ∑ eb : Fin 18 × Bool, u eb.1 at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  norm_num [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]

private theorem entropyMatrix_quadratic (x : Column → ℝ) :
    x ⬝ᵥ (entropyMatrix *ᵥ x) =
      ∑ p, ∑ s, (unflatten x p s) ^ 2 / uniformSpectralArray p s := by
  have h := columnLabel.sum_comp (fun l : DoubleRainbow.JointLabel =>
    (unflatten x l.1 l.2) ^ 2 / uniformSpectralArray l.1 l.2)
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [dotProduct, entropyMatrix, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro c _
  have hx : unflatten x (columnLabel c).1 (columnLabel c).2 = x c := by
    simp [unflatten]
  have hu : uniformSpectralArray (columnLabel c).1 (columnLabel c).2 =
      (SpectralHessianBorder.spectrumWeight c : ℝ) / 8100 := by
    change (1 / 9 : ℝ) * ((SpectrumData.weight (columnLabel c).2.val : ℝ) / 900) = _
    rw [columnLabel_spectrum]
    simp only [SpectralHessianBorder.spectrumWeight, Int.cast_natCast]
    ring
  rw [hx, hu, div_div_eq_mul_div]
  ring

private theorem ambient_quadratic (x : Column → ℝ) (hx : IsSpectralTangent (unflatten x)) :
    x ⬝ᵥ (ambient *ᵥ x) = negativeSpectralHessian (unflatten x) := by
  have hmatches :
      (∑ p, ∑ i, (factorEdgeMass (unflatten x p) i)^2 / (5 / 36 : ℝ)) =
        2 * ∑ e, ((edgeMatrix *ᵥ x) e)^2 / (5 / 36 : ℝ) := by
    rw [← colourPairEquiv.symm.sum_comp]
    change (∑ v : Fin 9, ∑ i : Fin 4,
      (factorEdgeMass (unflatten x (decodeColourPair v)) i)^2 / (5 / 36 : ℝ)) = _
    simp only [← spectralTangent_incident hx, ← edgeMatrix_mulVec]
    exact sum_incidence (fun e => ((edgeMatrix *ᵥ x) e)^2 / (5 / 36 : ℝ))
  rw [ambient, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    entropyMatrix_quadratic, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    negativeSpectralHessian, hmatches]
  simp only [dotProduct, ← sq, div_eq_mul_inv, ← Finset.sum_mul, smul_eq_mul]
  ring

/-- The real matrix acts on the exact tangent parameterization of the
spectral Taylor quadratic. -/
theorem H_quadratic (y : Fin 301 → ℝ) :
    y ⬝ᵥ (H *ᵥ y) = negativeSpectralHessian (spectralDirection y) := by
  let x := castMatrix ℝ tangentMatrix *ᵥ y
  have hdir : spectralDirection y = unflatten x := rfl
  rw [H_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, hdir, dotProduct_comm]
  exact ambient_quadratic x (hdir ▸ spectralDirection_isTangent y)

theorem H_isSymm : H.IsSymm := by
  have ha : ambientᵀ = ambient := by
    simp [ambient, entropyMatrix, transpose_mul, transpose_sub, transpose_smul]
  simp [Matrix.IsSymm, H_eq, transpose_mul, ha, Matrix.mul_assoc]

theorem H_posDef : H.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr H_isSymm)
  intro y hy
  rw [show star y = y from star_trivial _, H_quadratic]
  apply negativeSpectralHessian_pos (spectralDirection_isTangent y)
  intro hz
  apply hy
  exact spectralDirection_injective (hz.trans (map_zero spectralDirection).symm)

theorem H_det :
    H.det = (2 : ℝ)^175 * 3^1078 * 5^310 * 7^12 * 11^14 * 13 * 17 * 79^4 := by
  change ((Rat.castHom ℝ).mapMatrix (-restrictedHessian)).det = _
  rw [← RingHom.map_det, Matrix.det_neg, Fintype.card_fin, restrictedHessian_det]
  have hn : (-1 : ℚ)^301 = -1 := by decide +kernel
  rw [hn, neg_one_mul, neg_neg]
  simp

end QEDE060.ActualSpectralHessian
