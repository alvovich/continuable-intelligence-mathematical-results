import VolumeSamplingGap.Mean

/-! # Scaling the spectrum

Multiplying all eigenvalues by a common positive scalar multiplies both errors by that
scalar. Hence the normalization `((1 + q)⁻¹, (1 + q)⁻¹, 1, 1)` covers every positive spectrum
`(a, a, b, b)` with `0 < a < b`.
-/

open Matrix

namespace VolumeSamplingGap

/-- The trace residual of a selected pair for an arbitrary matrix. -/
noncomputable def pairErrorOf (K : Mat4) (pair : ColumnPair) : ℝ :=
  let K' := K.submatrix (pairSplit pair) (pairSplit pair)
  (K' - K'.submatrix id Sum.inl * K'.toBlocks₁₁⁻¹ * K'.submatrix Sum.inl id).trace

/-- The size-two volume-sampling weight of a selected pair for an arbitrary matrix. -/
noncomputable def pairWeightOf (K : Mat4) (pair : ColumnPair) : ℝ :=
  (K.submatrix (pairSplit pair) (pairSplit pair)).toBlocks₁₁.det

/-- The least trace residual over the six selections for an arbitrary matrix. -/
noncomputable def bestPairErrorOf (K : Mat4) : ℝ :=
  min (min (pairErrorOf K .p01) (pairErrorOf K .p23))
      (min (min (pairErrorOf K .p02) (pairErrorOf K .p13))
           (min (pairErrorOf K .p03) (pairErrorOf K .p12)))

/-- The weighted sum of trace residuals over the six selections. -/
noncomputable def weightedErrorSum (K : Mat4) : ℝ :=
  pairWeightOf K .p01 * pairErrorOf K .p01 + pairWeightOf K .p02 * pairErrorOf K .p02 +
    pairWeightOf K .p03 * pairErrorOf K .p03 + pairWeightOf K .p12 * pairErrorOf K .p12 +
    pairWeightOf K .p13 * pairErrorOf K .p13 + pairWeightOf K .p23 * pairErrorOf K .p23

/-- The sum of the six volume-sampling weights. -/
noncomputable def weightSum (K : Mat4) : ℝ :=
  pairWeightOf K .p01 + pairWeightOf K .p02 + pairWeightOf K .p03 + pairWeightOf K .p12 +
    pairWeightOf K .p13 + pairWeightOf K .p23

/-- The volume-sampling expectation of the trace residual for an arbitrary matrix. -/
noncomputable def volumeExpectationOf (K : Mat4) : ℝ := weightedErrorSum K / weightSum K

theorem bestPairError_eq_of (q : ℝ) (V : Mat4) :
    bestPairError q V = bestPairErrorOf (orbit q V) := rfl

theorem volumeSamplingExpectation_eq_of (q : ℝ) (V : Mat4) :
    volumeSamplingExpectation q V = volumeExpectationOf (orbit q V) := rfl

private theorem inv_smul_of_ne {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix m m ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (c • A).det := by
      rw [det_smul]
      intro hu
      exact h ((IsUnit.mul_iff.mp hu).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

private theorem submatrix_smul' {m n : Type*} (c : ℝ) (A : Matrix m m ℝ) (f : n → m)
    (g : n → m) : (c • A).submatrix f g = c • A.submatrix f g := rfl

private theorem submatrix_smul'' {m n o : Type*} (c : ℝ) (A : Matrix m m ℝ) (f : n → m)
    (g : o → m) : (c • A).submatrix f g = c • A.submatrix f g := rfl

private theorem toBlocks₁₁_smul {m n : Type*} (c : ℝ) (A : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (c • A).toBlocks₁₁ = c • A.toBlocks₁₁ := rfl

/-- Each trace residual is homogeneous of degree one. -/
theorem pairErrorOf_smul {c : ℝ} (hc : c ≠ 0) (K : Mat4) (pair : ColumnPair) :
    pairErrorOf (c • K) pair = c * pairErrorOf K pair := by
  have k3 : c * (c⁻¹ * c) = c := by field_simp
  unfold pairErrorOf
  simp only [submatrix_smul', submatrix_smul'', toBlocks₁₁_smul, inv_smul_of_ne hc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, k3]
  rw [← smul_sub, trace_smul, smul_eq_mul]

/-- Each volume-sampling weight is homogeneous of degree two. -/
theorem pairWeightOf_smul (c : ℝ) (K : Mat4) (pair : ColumnPair) :
    pairWeightOf (c • K) pair = c ^ 2 * pairWeightOf K pair := by
  unfold pairWeightOf
  rw [submatrix_smul', toBlocks₁₁_smul, det_smul, Fintype.card_fin]

/-- The least trace residual scales with a positive scalar. -/
theorem bestPairErrorOf_smul {c : ℝ} (hc : 0 < c) (K : Mat4) :
    bestPairErrorOf (c • K) = c * bestPairErrorOf K := by
  unfold bestPairErrorOf
  simp only [pairErrorOf_smul hc.ne', mul_min_of_nonneg _ _ hc.le]

/-- The volume-sampling expectation scales with a positive scalar. -/
theorem volumeExpectationOf_smul {c : ℝ} (hc : 0 < c) (K : Mat4) :
    volumeExpectationOf (c • K) = c * volumeExpectationOf K := by
  have hn : weightedErrorSum (c • K) = c ^ 2 * (c * weightedErrorSum K) := by
    unfold weightedErrorSum
    simp only [pairErrorOf_smul hc.ne', pairWeightOf_smul]
    ring
  have hd : weightSum (c • K) = c ^ 2 * weightSum K := by
    unfold weightSum
    simp only [pairWeightOf_smul]
    ring
  rw [volumeExpectationOf, volumeExpectationOf, hn, hd,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne'), mul_div_assoc]

/-- A spectrum `(a, a, b, b)` with `0 < a < b` is `b` times the normalized spectrum with
`q = b/a - 1`. -/
theorem orbit_scaling {a b : ℝ} (ha : 0 < a) (hab : a < b) (V : Mat4) :
    Vᵀ * diagonal ![a, a, b, b] * V = b • orbit (b / a - 1) V := by
  have hb : 0 < b := ha.trans hab
  have hd : diagonal ![a, a, b, b] =
      b • diagonal ![(1 + (b / a - 1))⁻¹, (1 + (b / a - 1))⁻¹, 1, 1] := by
    have h1 : b * (a / b) = a := by field_simp
    rw [show 1 + (b / a - 1) = b / a by ring, inv_div, ← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [h1]
  rw [orbit, hd, Matrix.mul_smul, Matrix.smul_mul]

/-- For every positive spectrum with two eigenvalues `0 < a < b` of multiplicity two, both
errors are `b` times those of the normalized spectrum with `q = b/a - 1`: the maximum over
the real orthogonal orbit is attained with value `b / s_*`, the volume-sampling expectation
is `b · 6(q + 2)/(q² + 6q + 6)`, and the strict gap persists. -/
theorem general_spectrum {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsGreatest {e : ℝ | ∃ V : Mat4, RealOrthogonal V ∧
        bestPairErrorOf (Vᵀ * diagonal ![a, a, b, b] * V) = e}
      (b * (threshold (b / a - 1))⁻¹) ∧
    ∀ V : Mat4, RealOrthogonal V →
      volumeExpectationOf (Vᵀ * diagonal ![a, a, b, b] * V) = b * samplingMean (b / a - 1) ∧
      bestPairErrorOf (Vᵀ * diagonal ![a, a, b, b] * V) <
        volumeExpectationOf (Vᵀ * diagonal ![a, a, b, b] * V) := by
  have hb : 0 < b := ha.trans hab
  have hq : 0 < b / a - 1 := by
    rw [sub_pos, one_lt_div ha]
    exact hab
  have hbest (V : Mat4) : bestPairErrorOf (Vᵀ * diagonal ![a, a, b, b] * V) =
      b * bestPairError (b / a - 1) V := by
    rw [orbit_scaling ha hab, bestPairErrorOf_smul hb, bestPairError_eq_of]
  have hmean (V : Mat4) : volumeExpectationOf (Vᵀ * diagonal ![a, a, b, b] * V) =
      b * volumeSamplingExpectation (b / a - 1) V := by
    rw [orbit_scaling ha hab, volumeExpectationOf_smul hb, volumeSamplingExpectation_eq_of]
  obtain ⟨⟨V₀, hV₀, he₀⟩, hmax⟩ := exact_double_double hq
  refine ⟨⟨⟨V₀, hV₀, by rw [hbest, he₀]⟩, ?_⟩, fun V hV => ⟨?_, ?_⟩⟩
  · rintro e ⟨V, hV, rfl⟩
    rw [hbest]
    exact mul_le_mul_of_nonneg_left (hmax ⟨V, hV, rfl⟩) hb.le
  · rw [hmean, volumeSamplingExpectation_eq hq hV]
  · rw [hbest, hmean]
    exact mul_lt_mul_of_pos_left (bestPairError_lt_volumeSamplingExpectation hq hV) hb

end VolumeSamplingGap
