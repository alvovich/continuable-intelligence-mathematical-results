import WignerDilation.Support.MinimumGramFactor

/-! # The ordinary real trace pairing on complex matrices -/

namespace WignerDilation.Support.MatrixTracePairing

open scoped ComplexOrder
open Matrix

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Real trace as the ordinary real linear functional on complex matrices. -/
def tr : Matrix Q Q ℂ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap Q ℝ ℂ)

omit [DecidableEq Q] in
@[simp] theorem tr_apply (A : Matrix Q Q ℂ) : tr A = A.trace.re := rfl

@[simp] theorem tr_one : tr (1 : Matrix Q Q ℂ) = Fintype.card Q := by
  simp [tr_apply, Matrix.trace_one]

/-- The trace pairing is real-linear in its right slot. -/
def pair (A : Matrix Q Q ℂ) : Matrix Q Q ℂ →ₗ[ℝ] ℝ :=
  tr.comp (LinearMap.mul ℝ (Matrix Q Q ℂ) A)

@[simp] theorem pair_apply (A B : Matrix Q Q ℂ) : pair A B = tr (A * B) := rfl

omit [DecidableEq Q] in
/-- Positivity of the ordinary trace pairing, reusing the exact Gram factorization. -/
theorem trace_product_nonnegative (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨r, _, C, hC⟩ := MinimumGramFactor.exists_minimum_factor B hB
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [← hC, Matrix.trace_mul_cycle']
  have hh : 0 ≤ (C * A * C.conjTranspose).trace.re := (RCLike.nonneg_iff.mp h).1
  simpa only [Matrix.mul_assoc] using hh

end

end WignerDilation.Support.MatrixTracePairing
