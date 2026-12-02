import VolumeSamplingGap.Geometry

open Matrix
open scoped Matrix

namespace VolumeSamplingGap

private def rawRows (a b : ℝ) : Mat4 :=
  !![1, 0, 0, -1;
     b, 2 * a, 2 * a, b;
     0, 1, -1, 0;
     2 * a, -b, -b, 2 * a]

private theorem rawRows_gram {a b : ℝ} (h : 4 * a ^ 2 + b ^ 2 = 1) :
    rawRows a b * (rawRows a b)ᵀ = (2 : ℝ) • (1 : Mat4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, rawRows] <;> nlinarith

/-- A real orthogonal matrix that attains the worst case. -/
noncomputable def attainingMatrix (q : ℝ) : Mat4 :=
  (√(2 : ℝ))⁻¹ • rawRows (√(balancedSquare q)) (√(unmatchedSquare q))

theorem attainingMatrix_orthogonal {q : ℝ} (hq : 0 < q) :
    RealOrthogonal (attainingMatrix q) := by
  obtain ⟨hM, hH, hsum⟩ := attaining_squares hq
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have ht : √(2 : ℝ) ≠ 0 := by positivity
  unfold RealOrthogonal attainingMatrix
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, rawRows_gram,
    smul_smul, smul_smul]
  · have hcoeff : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ * 2 = 1 := by
      field_simp [ht]
      nlinarith
    rw [hcoeff, one_smul]
  · rw [Real.sq_sqrt hM.le, Real.sq_sqrt hH.le, hsum]

theorem attainingMatrix_coordinates (q : ℝ) :
    coordinates (attainingMatrix q 0) (attainingMatrix q 1) =
      ⟨√(balancedSquare q), √(balancedSquare q), √(unmatchedSquare q),
        0, √(balancedSquare q), √(balancedSquare q)⟩ := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hscale : ((√(2 : ℝ))⁻¹) ^ 2 * 2 = 1 := by
    rw [inv_pow, hs]
    norm_num
  unfold coordinates minor attainingMatrix
  congr 1 <;> simp [rawRows, Matrix.smul_apply]
  all_goals
    ring_nf
    rw [mul_assoc, mul_comm _ (2 : ℝ), ← mul_assoc, hscale, one_mul]

private theorem square_le_one (p : Coordinates) (hp : p.IsUnitSimple) (pair : ColumnPair) :
    pair.square p ≤ 1 := by
  have h := hp.1
  unfold Coordinates.normSq at h
  cases pair <;> dsimp [ColumnPair.square] <;> nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02),
    sq_nonneg (p.p03), sq_nonneg (p.p12), sq_nonneg (p.p13), sq_nonneg (p.p23)]

theorem pair_reciprocal_pos {q : ℝ} (hq : 0 < q) (p : Coordinates)
    (hp : p.IsUnitSimple) (pair : ColumnPair) :
    0 < reciprocalError q (pair.square p) (pair.complement.square p) := by
  apply reciprocalError_pos hq _ (square_le_one p hp pair.complement)
  cases pair <;> exact sq_nonneg _

/-- The minimum trace residual among the six selections for a matrix in the orbit. -/
noncomputable def bestPairError (q : ℝ) (V : Mat4) : ℝ :=
  min (min (pairError q V .p01) (pairError q V .p23))
      (min (min (pairError q V .p02) (pairError q V .p13))
           (min (pairError q V .p03) (pairError q V .p12)))

private theorem min_inv_eq_inv_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a⁻¹ b⁻¹ = (max a b)⁻¹ := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (inv_le_inv₀ hb ha |>.mpr hab)]
  · rw [max_eq_left hba, min_eq_left (inv_le_inv₀ ha hb |>.mpr hba)]

theorem bestPairError_eq_inv_largestReciprocal {q : ℝ} (hq : 0 < q)
    {V : Mat4} (hV : RealOrthogonal V) :
    bestPairError q V = (largestReciprocal q (coordinates (V 0) (V 1)))⁻¹ := by
  obtain ⟨hx, hy, hxy⟩ := row_orthonormal hV
  let p := coordinates (V 0) (V 1)
  have hp := coordinates_unitSimple hx hy hxy
  have h01 := pair_reciprocal_pos hq p hp .p01
  have h23 := pair_reciprocal_pos hq p hp .p23
  have h02 := pair_reciprocal_pos hq p hp .p02
  have h13 := pair_reciprocal_pos hq p hp .p13
  have h03 := pair_reciprocal_pos hq p hp .p03
  have h12 := pair_reciprocal_pos hq p hp .p12
  unfold bestPairError largestReciprocal
  simp only [pairError_eq_inv_reciprocal hq hV]
  simp only [ColumnPair.complement, ColumnPair.square] at h01 h23 h02 h13 h03 h12 ⊢
  rw [min_inv_eq_inv_max h01 h23, min_inv_eq_inv_max h02 h13, min_inv_eq_inv_max h03 h12]
  rw [min_inv_eq_inv_max (lt_max_of_lt_left h02) (lt_max_of_lt_left h03)]
  rw [min_inv_eq_inv_max (lt_max_of_lt_left h01) (lt_max_of_lt_left (lt_max_of_lt_left h02))]

theorem bestPairError_le {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V) :
    bestPairError q V ≤ (threshold q)⁻¹ := by
  obtain ⟨hx, hy, hxy⟩ := row_orthonormal hV
  have h := threshold_le_largestReciprocal hq (coordinates_unitSimple hx hy hxy)
  rw [bestPairError_eq_inv_largestReciprocal hq hV]
  exact (inv_le_inv₀ ((threshold_pos hq).trans_le h) (threshold_pos hq)).mpr h

theorem attainingMatrix_bestPairError {q : ℝ} (hq : 0 < q) :
    bestPairError q (attainingMatrix q) = (threshold q)⁻¹ := by
  have hV := attainingMatrix_orthogonal hq
  obtain ⟨hx, hy, hxy⟩ := row_orthonormal hV
  have hp := coordinates_unitSimple hx hy hxy
  obtain ⟨hM, hH, _⟩ := attaining_squares hq
  rw [bestPairError_eq_inv_largestReciprocal hq hV]
  congr 1
  apply largestReciprocal_eq_threshold_of_squares hq hp <;>
    rw [attainingMatrix_coordinates] <;> dsimp only <;>
    first | exact Real.sq_sqrt hM.le | exact Real.sq_sqrt hH.le | norm_num

/-- The exact attained maximum on the real orthogonal orbit. -/
theorem exact_double_double {q : ℝ} (hq : 0 < q) :
    IsGreatest {error : ℝ | ∃ V : Mat4, RealOrthogonal V ∧ bestPairError q V = error}
      (threshold q)⁻¹ := by
  refine ⟨⟨attainingMatrix q, attainingMatrix_orthogonal hq,
    attainingMatrix_bestPairError hq⟩, ?_⟩
  rintro error ⟨V, hV, rfl⟩
  exact bestPairError_le hq hV

theorem strict_double_double_gap {q : ℝ} (hq : 0 < q) {V : Mat4} (hV : RealOrthogonal V) :
    bestPairError q V < samplingMean q :=
  (bestPairError_le hq hV).trans_lt (reciprocal_threshold_lt_samplingMean hq)

end VolumeSamplingGap
