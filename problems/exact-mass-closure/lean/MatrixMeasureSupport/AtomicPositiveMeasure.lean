import MatrixMeasureSupport.PositiveMatrixMeasure

/-! # Positive matrix Dirac measures -/

namespace MatrixMeasureSupport.AtomicPositiveMeasure

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder

variable {𝕜 Q Y : Type*} [RCLike 𝕜] [MeasurableSpace Y]

/-- A positive matrix mass defines a positive Dirac measure. -/
theorem dirac_positive (y : Y) {A : Matrix Q Q 𝕜} (hA : A.PosSemidef) :
    PositiveMatrixMeasure.Positive (VectorMeasure.dirac y A) := by
  intro s hs
  by_cases hy : y ∈ s
  · simpa only [VectorMeasure.dirac_apply_of_mem hs hy] using hA
  · simpa only [VectorMeasure.dirac_apply_of_notMem hy] using Matrix.PosSemidef.zero

end MatrixMeasureSupport.AtomicPositiveMeasure
