import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-! # Trace bound for positive matrices -/

namespace LowRankFiltering.PositiveMatrixTrace

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]

/-- The real trace dominates the Euclidean operator norm on the positive cone. -/
theorem norm_le_real_trace {A : Matrix Q Q 𝕜} (hA : A.PosSemidef) :
    ‖A‖ ≤ RCLike.re A.trace := by
  have he : RCLike.re A.trace = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [he]
  conv_lhs => rw [hA.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.norm_ofReal,
    abs_of_nonneg (hA.eigenvalues_nonneg i)] using
    (Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))

end LowRankFiltering.PositiveMatrixTrace
