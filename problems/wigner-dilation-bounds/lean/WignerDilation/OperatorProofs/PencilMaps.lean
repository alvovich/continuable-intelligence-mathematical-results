import WignerDilation.OperatorProofs.FunctionalUCP
import WignerDilation.OperatorProofs.MatrixAmplification

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The actual affine matrix pencils and their scalar duals -/

namespace WignerDilation.OperatorProofs

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A ι Q : Type*} [CStarAlgebra A] [Fintype ι]

/-- The affine matrix pencil in its unital algebra. The constant coefficient is `none`. -/
noncomputable def affineMatrixPencil (Y : ι → A) :
    (Option ι → Matrix Q Q ℂ) →ₗ[ℂ] CStarMatrix Q Q A where
  toFun C := CStarMatrix.ofMatrix fun a b => C none a b • (1 : A) + ∑ i, C (some i) a b • Y i
  map_add' C D := by
    apply CStarMatrix.ext
    intro a b
    change (C none a b + D none a b) • (1 : A) +
        (∑ i, (C (some i) a b + D (some i) a b) • Y i) = _
    simp only [add_smul, Finset.sum_add_distrib]
    change _ = (C none a b • (1 : A) + ∑ i, C (some i) a b • Y i) +
      (D none a b • (1 : A) + ∑ i, D (some i) a b • Y i)
    abel
  map_smul' c C := by
    apply CStarMatrix.ext
    intro a b
    change (c * C none a b) • (1 : A) + (∑ i, (c * C (some i) a b) • Y i) =
      c • (C none a b • (1 : A) + ∑ i, C (some i) a b • Y i)
    simp only [smul_smul, smul_add, Finset.smul_sum]

theorem affineMatrixPencil_apply (Y : ι → A) (C : Option ι → Matrix Q Q ℂ) (a b : Q) :
    affineMatrixPencil Y C a b = C none a b • (1 : A) + ∑ i, C (some i) a b • Y i :=
  rfl

theorem affineMatrixPencil_star {Y : ι → A} (hY : ∀ i, IsSelfAdjoint (Y i))
    (C : Option ι → Matrix Q Q ℂ) :
    affineMatrixPencil Y (star C) = star (affineMatrixPencil Y C) := by
  apply CStarMatrix.ext
  intro a b
  simp only [affineMatrixPencil_apply, CStarMatrix.star_apply, Pi.star_apply, Matrix.star_apply,
    star_add, star_smul, star_one, star_sum, fun i => (hY i).star_eq]

variable [Fintype Q]

/-- Pair a matrix block with the diagonal tensor vector without dropping the off-diagonal
coordinate pairs. -/
noncomputable def diagonalPairing :
    CStarMatrix Q Q (Matrix Q Q ℂ) →ₗ[ℂ] ℂ where
  toFun M := ∑ a, ∑ b, M a b a b
  map_add' M N := by
    simp [CStarMatrix.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c M := by
    simp [CStarMatrix.smul_apply, Matrix.smul_apply, Finset.mul_sum]

theorem diagonalPairing_apply (M : CStarMatrix Q Q (Matrix Q Q ℂ)) :
    diagonalPairing M = ∑ a, ∑ b, M a b a b := rfl

theorem diagonalPairing_star (M : CStarMatrix Q Q (Matrix Q Q ℂ)) :
    diagonalPairing (star M) = star (diagonalPairing M) := by
  simp only [diagonalPairing_apply, CStarMatrix.star_apply, Matrix.star_apply, star_sum]
  exact Finset.sum_comm

variable [DecidableEq Q]

/-- A positive matrix pencil has nonnegative diagonal-vector evaluation. -/
theorem diagonalPairing_nonneg (M : CStarMatrix Q Q (Matrix Q Q ℂ)) (hM : 0 ≤ M) :
    0 ≤ diagonalPairing M := by
  refine Complex.nonneg_iff.mpr ⟨blockDiagonal_sum_nonneg hM, ?_⟩
  have h := diagonalPairing_star M
  rw [(IsSelfAdjoint.of_nonneg hM).star_eq] at h
  have h' := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at h'
  linarith

end WignerDilation.OperatorProofs
