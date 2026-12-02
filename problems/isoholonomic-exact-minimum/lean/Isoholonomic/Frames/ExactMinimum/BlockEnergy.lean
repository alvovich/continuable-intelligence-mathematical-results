import Isoholonomic.Frames.IsoholonomicBridge
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/-!
# Block energy in the isoholonomic problem

The off-diagonal block of a Hermitian generator is the velocity of the
associated horizontal frame in units of the exponential frequency.
-/

namespace Isoholonomic.BlockEnergy

open Matrix
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Hilbert–Schmidt norm, with no dimension-dependent factor. -/
noncomputable def hilbertSchmidtSq (B : Matrix ι κ ℂ) : ℝ :=
  ∑ j, ∑ i, ‖B i j‖ ^ 2

theorem trace_gram_re (B : Matrix ι κ ℂ) :
    (Bᴴ * B).trace.re = hilbertSchmidtSq B := by
  exact
    Isoholonomic.Frames.IsoholonomicBridge.trace_conjTranspose_mul_self_re
    B

private theorem trace_blocks (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

variable [DecidableEq ι] [DecidableEq κ]

/-- The trace of the square equals the traces of the squared compressions
plus twice the off-diagonal squared Hilbert–Schmidt norm. -/
theorem trace_square_blocks (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (D : Matrix κ κ ℂ) :
    ((Matrix.fromBlocks A B Bᴴ D) ^ 2).trace.re =
      (A ^ 2).trace.re + (D ^ 2).trace.re + 2 * hilbertSchmidtSq B := by
  simp only [pow_two, Matrix.fromBlocks_multiply, trace_blocks, Matrix.trace_add,
    Complex.add_re]
  rw [Matrix.trace_mul_comm B Bᴴ, trace_gram_re]
  ring

/-- Normal form with zero complementary compression. -/
theorem trace_square_zero_compression (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) :
    ((Matrix.fromBlocks A B Bᴴ 0) ^ 2).trace.re - (A ^ 2).trace.re =
      2 * hilbertSchmidtSq B := by
  rw [trace_square_blocks]
  simp

end Isoholonomic.BlockEnergy

#print axioms Isoholonomic.BlockEnergy.trace_square_blocks
#print axioms Isoholonomic.BlockEnergy.trace_square_zero_compression
