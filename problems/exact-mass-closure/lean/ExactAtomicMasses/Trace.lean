import ExactAtomicMasses.Interval

/-! # Identification of the scalar moment equations with trace tests -/

namespace ExactAtomicMasses

open Matrix

/-- The trace of the mass against the identity. -/
theorem identity_test (A : Mass) : ((1 * A).trace).re = a A + d A := by
  simp [Matrix.trace, Fin.sum_univ_two, a, d]

/-- The trace of the mass against the second test. -/
theorem balance_test (x : ℝ) (A : Mass) : ((diag (-x) 1 * A).trace).re = d A - x * a A := by
  simp [Matrix.trace, Fin.sum_univ_two, a, d, diag, Matrix.diagonal_mul]
  ring

/-- The trace of the mass against the third test. -/
theorem support_test (x : ℝ) (A : Mass) : ((diag 0 x * A).trace).re = x * d A := by
  simp [Matrix.trace, Fin.sum_univ_two, d, diag, Matrix.diagonal_mul]

end ExactAtomicMasses
