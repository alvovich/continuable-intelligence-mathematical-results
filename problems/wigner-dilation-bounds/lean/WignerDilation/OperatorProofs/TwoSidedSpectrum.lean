import WignerDilation.OperatorProofs.FockVacuumResolvent

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # A two-sided operator order interval bounds the exact C-star norm -/

open scoped CStarAlgebra

namespace WignerDilation.OperatorProofs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The ordinary norm of a self-adjoint operator fits its symmetric order interval. -/
theorem opNorm_le_of_two_sided {X : A} (hX : IsSelfAdjoint X) {r : ℝ} (hr : 0 ≤ r)
    (upper : X ≤ algebraMap ℝ A r) (lower : -X ≤ algebraMap ℝ A r) :
    ‖X‖ ≤ r := by
  let Q := algebraMap ℝ A r
  have qp : 0 ≤ Q + X := neg_le_iff_add_nonneg.mp lower
  have qm : 0 ≤ Q - X := sub_nonneg.mpr upper
  have comm : X * Q = Q * X := (Algebra.commutes r X).symm
  have eq₁ : (Q - X) * (Q + X) = Q * Q - X * X := by
    rw [sub_mul, mul_add, mul_add, comm]
    abel
  have eq₂ : (Q + X) * (Q - X) = Q * Q - X * X := by
    rw [add_mul, mul_sub, mul_sub, comm]
    abel
  have psd := Commute.mul_nonneg qm qp (show Commute (Q - X) (Q + X) from eq₁.trans eq₂.symm)
  rw [eq₁] at psd
  have square : 0 ≤ X * X := by
    have h := star_mul_self_nonneg X
    rwa [hX.star_eq] at h
  have bound : X * X ≤ algebraMap ℝ A (r * r) := by
    rw [map_mul]
    exact sub_nonneg.mp psd
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (X * X) (mul_nonneg hr hr) square).mpr bound
  have he := CStarRing.norm_star_mul_self (x := X)
  rw [hX.star_eq] at he
  rw [he] at hn
  nlinarith [norm_nonneg X]

end WignerDilation.OperatorProofs
