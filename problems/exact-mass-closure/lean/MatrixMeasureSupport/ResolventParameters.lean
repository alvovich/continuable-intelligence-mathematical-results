import MatrixMeasureSupport.MatrixParameterCompact

/-! # Restriction of the operator norm along the real scalar field -/

noncomputable section
namespace MatrixMeasureSupport.ResolventParameters

open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 N : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]

local instance matrixRealNormedSpace {M K : Type*} [Fintype M] [Fintype K] [DecidableEq K] :
    NormedSpace ℝ (Matrix M K 𝕜) where
  norm_smul_le r A := by
    have he : r • A = (r : 𝕜) • A := by
      ext i j
      exact RCLike.real_smul_eq_coe_mul r (A i j)
    rw [he]
    simpa only [RCLike.norm_ofReal, Real.norm_eq_abs] using norm_smul_le (r : 𝕜) A
local instance matrixRealNormedAlgebra : NormedAlgebra ℝ (Matrix N N 𝕜) where
  norm_smul_le := norm_smul_le

end MatrixMeasureSupport.ResolventParameters
