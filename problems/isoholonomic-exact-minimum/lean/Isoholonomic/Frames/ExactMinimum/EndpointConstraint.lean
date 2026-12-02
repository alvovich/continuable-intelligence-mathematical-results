import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Local equations for a fixed endpoint on the complex Stiefel manifold. -/

namespace Isoholonomic.EndpointConstraint

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Near a fixed frame, the equations saying that the normal coordinate and
the skew part of the upper compression vanish impose the exact endpoint. -/
theorem eq_frame_of_coordinates (E F : Matrix ι κ ℂ)
    (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    (hNormal : F = E * (Eᴴ * F))
    (hSkew : (Eᴴ * F)ᴴ = Eᴴ * F)
    (hUnit : IsUnit (Eᴴ * F + 1)) :
    F = E := by
  let A := Eᴴ * F
  change F = E * A at hNormal
  change Aᴴ = A at hSkew
  change IsUnit (A + 1) at hUnit
  have hSquare : A * A = 1 := by
    nth_rw 1 [hNormal] at hF
    rw [hNormal, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ E A, hE, Matrix.one_mul, hSkew] at hF
    exact hF
  have hProd : (A - 1) * (A + 1) = 0 := by
    rw [sub_mul, mul_add, hSquare, mul_one, one_mul]
    abel
  obtain ⟨U, hU⟩ := hUnit
  have hzero : A - 1 = 0 := by
    calc
      A - 1 = ((A - 1) * (A + 1)) * (↑U⁻¹ : Matrix κ κ ℂ) := by
        rw [hU.symm, Matrix.mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [hProd, zero_mul]
  have hA : A = 1 := sub_eq_zero.mp hzero
  rw [hNormal, hA, Matrix.mul_one]

end Isoholonomic.EndpointConstraint

#print axioms Isoholonomic.EndpointConstraint.eq_frame_of_coordinates
