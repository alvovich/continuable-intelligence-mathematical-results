import OjaSubspaceTracking.Continuation
import OjaSubspaceTracking.Base

namespace OjaSubspaceTracking

open Matrix Set Metric
open scoped Matrix.Norms.Frobenius NNReal

noncomputable section

variable {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]

omit [Fintype m] [Fintype n] in
/-- Taking a coordinate of the genuine Frobenius derivative gives the entrywise derivative. -/
theorem EntryDerivative.of_hasDerivAt [Finite m] [Finite n] {X : ℝ → Matrix m n ℂ}
    {V : Matrix m n ℂ} {t : ℝ} (hX : HasDerivAt X V t) :
    EntryDerivative X V t := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  intro i j
  let L : Matrix m n ℂ →ₗ[ℝ] ℂ := {
    toFun := fun A ↦ A i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX

/-- The literal Oja field, with the continuous matrix coefficient already divided by epsilon. -/
def ojaField [DecidableEq m] (A : Matrix m m ℂ) (U : Matrix m r ℂ) : Matrix m r ℂ :=
  (1 - U * Uᴴ) * A * U

/-- The Stiefel manifold of the original rectangular shape has its exact Frobenius radius. -/
theorem norm_of_stiefel [DecidableEq r] (U : Matrix m r ℂ) (hU : Uᴴ * U = 1) :
    ‖U‖ = Real.sqrt (Fintype.card r) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Finset.sum_comm]
  have hc (j : r) : ∑ i, ‖U i j‖ ^ (2 : ℝ) = 1 := by
    have h := congrArg Complex.re (congrFun₂ hU j j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [mul_comm (star (U i j)), Real.rpow_two, Complex.sq_norm]
    change Complex.normSq (U i j) = (U i j * (starRingEnd ℂ) (U i j)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
  calc
    _ = ∑ _ : r, (1 : ℝ) := Finset.sum_congr rfl (fun j _ ↦ hc j)
    _ = _ := by simp

private theorem norm_mul4_le {j : Type*} [Fintype j]
    (A : Matrix m n ℂ) (B : Matrix n r ℂ) (C : Matrix r s ℂ) (D : Matrix s j ℂ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by
  calc
    _ ≤ ‖A * B * C‖ * ‖D‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖A * B‖ * ‖C‖) * ‖D‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ ≤ _ := by gcongr; exact Matrix.frobenius_norm_mul _ _

/-- The Oja field is uniformly Lipschitz on a fixed Frobenius ball when its coefficient is
bounded in Frobenius norm. -/
theorem ojaField_diff_le [DecidableEq m] {A : Matrix m m ℂ} {X Y : Matrix m r ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) :
    ‖ojaField A X - ojaField A Y‖ ≤ (‖A‖ * (1 + 3 * R ^ 2)) * ‖X - Y‖ := by
  have he : ojaField A X - ojaField A Y = A * (X - Y) -
      ((X - Y) * Xᴴ * A * X + Y * (Xᴴ - Yᴴ) * A * X + Y * Yᴴ * A * (X - Y)) := by
    simp only [ojaField, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hb₁ : ‖(X - Y) * Xᴴ * A * X‖ ≤ ‖X - Y‖ * R * ‖A‖ * R :=
    (norm_mul4_le _ _ _ _).trans (by rw [frobenius_norm_conjTranspose]; gcongr)
  have hb₂ : ‖Y * (Xᴴ - Yᴴ) * A * X‖ ≤ R * ‖X - Y‖ * ‖A‖ * R :=
    (norm_mul4_le _ _ _ _).trans (by rw [← conjTranspose_sub, frobenius_norm_conjTranspose]; gcongr)
  have hb₃ : ‖Y * Yᴴ * A * (X - Y)‖ ≤ R * R * ‖A‖ * ‖X - Y‖ :=
    (norm_mul4_le _ _ _ _).trans (by rw [frobenius_norm_conjTranspose]; gcongr)
  rw [he]
  apply (norm_sub_le _ _).trans
  have h1 := norm_add_le ((X - Y) * Xᴴ * A * X + Y * (Xᴴ - Yᴴ) * A * X)
    (Y * Yᴴ * A * (X - Y))
  have h2 := norm_add_le ((X - Y) * Xᴴ * A * X) (Y * (Xᴴ - Yᴴ) * A * X)
  nlinarith only [Matrix.frobenius_norm_mul A (X - Y), h1, h2, hb₁, hb₂, hb₃]

/-- The literal two-block graph Riccati field has an explicit Frobenius Lipschitz estimate. -/
theorem graphField_diff_le {A : Matrix r r ℂ} {B : Matrix r s ℂ} {C : Matrix s r ℂ}
    {D : Matrix s s ℂ} {Z W : Matrix s r ℂ} {R : ℝ}
    (hZ : ‖Z‖ ≤ R) (hW : ‖W‖ ≤ R) :
    ‖graphField A B C D Z - graphField A B C D W‖ ≤
      (‖D‖ + ‖A‖ + 2 * ‖B‖ * R) * ‖Z - W‖ := by
  have he : graphField A B C D Z - graphField A B C D W =
      (D * (Z - W) - (Z - W) * A) - ((Z - W) * B * Z + W * B * (Z - W)) := by
    simp only [graphField, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hB₁ : ‖(Z - W) * B * Z‖ ≤ ‖Z - W‖ * ‖B‖ * R := by
    apply (Matrix.frobenius_norm_mul _ _).trans
    gcongr
    exact Matrix.frobenius_norm_mul _ _
  have hB₂ : ‖W * B * (Z - W)‖ ≤ R * ‖B‖ * ‖Z - W‖ := by
    apply (Matrix.frobenius_norm_mul _ _).trans
    gcongr
    exact (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  rw [he]
  apply (norm_sub_le _ _).trans
  have h1 := norm_sub_le (D * (Z - W)) ((Z - W) * A)
  have h2 := norm_add_le ((Z - W) * B * Z) (W * B * (Z - W))
  nlinarith only [h1, h2, Matrix.frobenius_norm_mul D (Z - W),
    Matrix.frobenius_norm_mul (Z - W) A, hB₁, hB₂]

end

end OjaSubspaceTracking
