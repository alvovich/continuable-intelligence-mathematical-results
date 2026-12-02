import VolumeSamplingGap.Extremum

open Matrix

namespace VolumeSamplingGap

private theorem det_selected_mul_det_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (K : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hK : K.PosDef) :
    K.det =
      K.toBlocks₁₁.det * (K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).det := by
  let A := K.toBlocks₁₁
  have hA : A.PosDef := hK.submatrix Sum.inl_injective
  let : Invertible A := hA.isUnit.invertible
  simpa only [A, Matrix.fromBlocks_toBlocks, Matrix.invOf_eq_nonsing_inv] using
    Matrix.det_fromBlocks₁₁ A K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂

private theorem selected_det_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (K : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hK : K.PosDef) :
    K.toBlocks₁₁.det = K.det * (K⁻¹.toBlocks₂₂).det := by
  have h := det_selected_mul_det_schur K hK
  rw [schur_eq_inverse_block K hK, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h
  have hJ : (K⁻¹.toBlocks₂₂).PosDef := hK.inv.submatrix Sum.inr_injective
  exact (eq_mul_inv_iff_mul_eq₀ hJ.det_pos.ne').mp h |>.symm

/-- The size-two volume-sampling weight before normalization. -/
noncomputable def pairWeight (q : ℝ) (V : Mat4) (pair : ColumnPair) : ℝ :=
  ((orbit q V).submatrix (pairSplit pair) (pairSplit pair)).toBlocks₁₁.det

private theorem pairWeight_pos {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V)
    (pair : ColumnPair) : 0 < pairWeight q V pair := by
  exact ((orbit_posDef hq hV).submatrix
    ((pairSplit pair).injective.comp Sum.inl_injective)).det_pos

private theorem pairWeight_eq {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V)
    (pair : ColumnPair) :
    pairWeight q V pair = (orbit q V).det *
      (1 + q + q * (q + 1) * pair.square (coordinates (V 0) (V 1)) -
        q * pair.complement.square (coordinates (V 0) (V 1))) := by
  let e := pairSplit pair
  let K := (orbit q V).submatrix e e
  have hK : K.PosDef := (orbit_posDef hq hV).submatrix e.injective
  have hd := (inverseBlock_trace_det q hV pair).2
  change K.toBlocks₁₁.det = _
  rw [selected_det_eq K hK]
  unfold K
  rw [Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv _ e e,
    orbit_inv hq hV, hd]

private theorem pairWeight_mul_pairError {q : ℝ} (hq : 0 < q)
    {V : Mat4} (hV : RealOrthogonal V) (pair : ColumnPair) :
    pairWeight q V pair * pairError q V pair =
      (orbit q V).det *
        (2 + q + q * pair.square (coordinates (V 0) (V 1)) -
          q * pair.complement.square (coordinates (V 0) (V 1))) := by
  have h := pairWeight_pos hq hV pair
  rw [pairWeight_eq hq hV] at h ⊢
  have hdet := (orbit_posDef hq hV).det_pos
  have hblock := pos_of_mul_pos_right h hdet.le
  rw [pairError_eq_inv_reciprocal hq hV pair, reciprocalError, inv_div]
  field_simp [hblock.ne']

private def sumPairs (f : ColumnPair → ℝ) : ℝ :=
  f .p01 + f .p02 + f .p03 + f .p12 + f .p13 + f .p23

/-- The expectation over the six subsets with weights proportional to their principal minors. -/
noncomputable def volumeSamplingExpectation (q : ℝ) (V : Mat4) : ℝ :=
  sumPairs (fun pair ↦ pairWeight q V pair * pairError q V pair) /
    sumPairs (pairWeight q V)

theorem volumeSamplingExpectation_eq {q : ℝ} (hq : 0 < q) {V : Mat4}
    (hV : RealOrthogonal V) :
    volumeSamplingExpectation q V = samplingMean q := by
  obtain ⟨hx, hy, hxy⟩ := row_orthonormal hV
  let p := coordinates (V 0) (V 1)
  have hp : p.normSq = 1 := (coordinates_unitSimple hx hy hxy).1
  have hdet := (orbit_posDef hq hV).det_pos
  have hw : sumPairs (pairWeight q V) = (orbit q V).det * (q ^ 2 + 6 * q + 6) := by
    unfold sumPairs
    simp only [pairWeight_eq hq hV, ColumnPair.square, ColumnPair.complement]
    unfold Coordinates.normSq at hp
    linear_combination (orbit q V).det * q ^ 2 * hp
  have he : sumPairs (fun pair ↦ pairWeight q V pair * pairError q V pair) =
      (orbit q V).det * (6 * (q + 2)) := by
    unfold sumPairs
    simp only [pairWeight_mul_pairError hq hV, ColumnPair.square, ColumnPair.complement]
    ring
  rw [volumeSamplingExpectation, hw, he, samplingMean, mul_div_mul_left _ _ hdet.ne']

theorem bestPairError_lt_volumeSamplingExpectation {q : ℝ} (hq : 0 < q) {V : Mat4}
    (hV : RealOrthogonal V) :
    bestPairError q V < volumeSamplingExpectation q V := by
  rw [volumeSamplingExpectation_eq hq hV]
  exact strict_double_double_gap hq hV

theorem samplingMean_at_two : samplingMean 2 = 12 / 11 := by
  norm_num [samplingMean]

end VolumeSamplingGap
