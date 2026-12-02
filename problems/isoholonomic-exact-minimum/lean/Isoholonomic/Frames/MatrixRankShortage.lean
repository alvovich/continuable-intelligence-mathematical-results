import Isoholonomic.Frames.SpectralRankShortage
import Isoholonomic.Frames.PositiveMatrixGeometry

/-! # Exact spectral-norm rank shortage for finite Hermitian matrices -/

namespace Isoholonomic.Frames.MatrixRankShortage

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]

/-- The matrix statement uses the canonical ordered Hermitian eigenvalues. -/
theorem eigenvalue_le_norm_error (D T : Matrix Q Q 𝕜) (hD : D.IsHermitian)
    (k : ℕ) (hk : k < Fintype.card Q) (hT : T.rank ≤ k) :
    hD.eigenvalues₀ ⟨k, hk⟩ ≤ ‖D - T‖ := by
  have hr : Module.finrank 𝕜 (Matrix.toEuclideanLin T).range ≤ k := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (T.rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun Q 𝕜).toBasis (EuclideanSpace.basisFun Q 𝕜).toBasis) ▸ hT
  have hh := SpectralRankShortage.eigenvalue_le_norm_error_of_dim (Matrix.toEuclideanLin D)
    (Matrix.toEuclideanLin T) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD)
    finrank_euclideanSpace k hk hr
  simpa only [Matrix.IsHermitian.eigenvalues₀, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    map_sub] using hh

/-- Eigenvalues beyond the matrix dimension are zero, making all external dimensions meaningful. -/
def excludedEigenvalue (D : Matrix Q Q 𝕜) (hD : D.IsHermitian) (k : ℕ) : ℝ :=
  if hk : k < Fintype.card Q then hD.eigenvalues₀ ⟨k, hk⟩ else 0

/-- Rank shortage includes the no-shortage branch without an out-of-range eigenvalue. -/
theorem excludedEigenvalue_le_norm_error (D T : Matrix Q Q 𝕜) (hD : D.IsHermitian)
    (k : ℕ) (hT : T.rank ≤ k) : excludedEigenvalue D hD k ≤ ‖D - T‖ := by
  unfold excludedEigenvalue
  split_ifs with hk
  · exact eigenvalue_le_norm_error D T hD k hk hT
  · exact norm_nonneg _

end

end Isoholonomic.Frames.MatrixRankShortage
