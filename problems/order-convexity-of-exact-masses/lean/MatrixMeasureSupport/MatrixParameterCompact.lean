import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix

/-! # Closedness of the positive matrix cone -/

namespace MatrixMeasureSupport.MatrixParameterCompact
open Matrix Set Metric
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {𝕜 N Q : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]
  [Fintype Q] [DecidableEq Q]

omit [Fintype N] [DecidableEq N] in
variable [Finite N] in
/-- Closedness of the positive cone, over either real or complex scalars. -/
theorem positive_cone_closed : IsClosed {A : Matrix N N 𝕜 | A.PosSemidef} := by
  classical
  let := Fintype.ofFinite N
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec]
  apply IsClosed.inter
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · change IsClosed {A : Matrix N N 𝕜 | ∀ x, 0 ≤ star x ⬝ᵥ A *ᵥ x}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

end MatrixMeasureSupport.MatrixParameterCompact
