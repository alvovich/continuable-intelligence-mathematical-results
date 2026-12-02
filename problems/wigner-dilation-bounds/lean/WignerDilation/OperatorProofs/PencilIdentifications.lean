import WignerDilation.OperatorProofs.PencilMaps
import WignerDilation.OperatorProofs.PencilGaussian
import WignerDilation.OperatorProofs.RectangularCompression

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The block and Kronecker norms are the same finite pencil norm -/

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section

variable {d k N : ℕ}

private def flattenBlocksStarAlgEquiv :
    CStarMatrix (Fin k) (Fin k) (Matrix (Fin N) (Fin N) ℂ) ≃⋆ₐ[ℂ]
      Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ where
  __ := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k)
    (A := Matrix (Fin N) (Fin N) ℂ)).symm.toAlgEquiv.trans (Matrix.compAlgEquiv (Fin k) (Fin N) ℂ ℂ)
  map_star' _ := rfl
  map_smul' _ _ := rfl

private theorem flattenBlocksStarAlgEquiv_apply
    (X : CStarMatrix (Fin k) (Fin k) (Matrix (Fin N) (Fin N) ℂ))
    (a b : Fin k × Fin N) :
    flattenBlocksStarAlgEquiv X a b = X a.1 b.1 a.2 b.2 := rfl

/-- The actual finite affine pencil has the block matrix norm of the Gaussian model. -/
theorem norm_affineMatrixPencil_gue_eq
    (C : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ)
    (g : Fin d × (Fin N × Fin N) → ℝ) :
    ‖affineMatrixPencil (fun i : Fin d => gueMatrix (fun p => g (i, p))) C‖ =
    ‖gueAffinePencil (C none) (fun i => C (some i)) g‖ := by
  have h : flattenBlocksStarAlgEquiv
      (affineMatrixPencil (fun i : Fin d => gueMatrix (fun p => g (i, p))) C) =
      gueAffinePencil (C none) (fun i => C (some i)) g := by
    ext a b
    rw [flattenBlocksStarAlgEquiv_apply, affineMatrixPencil_apply]
    simp only [gueAffinePencil, Matrix.add_apply, Matrix.sum_apply, kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [← h]
  exact (StarAlgEquiv.norm_map flattenBlocksStarAlgEquiv _).symm

end

end WignerDilation.OperatorProofs
