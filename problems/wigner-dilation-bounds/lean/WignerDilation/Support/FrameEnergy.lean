import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The matrix identity for normal motion -/

namespace WignerDilation.Support.FrameEnergy

open Matrix

variable {N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]

/-- The normal-motion integrand is the Gram energy minus the squared constant connection. -/
theorem normalized_integrand (X H : Matrix N Q ℂ) (P : Matrix Q Q ℂ)
    (hP : P.IsHermitian) (hc : X.conjTranspose * H = P) :
    H.conjTranspose * (1 - X * X.conjTranspose) * H = H.conjTranspose * H - P * P := by
  have hh : H.conjTranspose * X = P := by
    have h := congrArg Matrix.conjTranspose hc
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq] using h
  calc
    _ = H.conjTranspose * H - (H.conjTranspose * X) * (X.conjTranspose * H) := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hc, hh]

end WignerDilation.Support.FrameEnergy
