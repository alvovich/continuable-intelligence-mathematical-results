import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing

namespace LowRankFiltering

open Matrix

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Drift of the estimation error under a prescribed deterministic gain. -/
def errorDrift (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix n p ℝ) :
    Matrix n n ℝ :=
  A - K * C

/-- Covariance derivative under independent unit-covariance observation noise. -/
def actualCovarianceRhs (A Q : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix n p ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  errorDrift A C K * V + V * (errorDrift A C K)ᵀ + Q + K * Kᵀ

/-- The Kalman–Bucy Riccati vector field. -/
def riccatiRhs (A Q : Matrix n n ℝ) (C : Matrix p n ℝ) (P : Matrix n n ℝ) :
    Matrix n n ℝ :=
  A * P + P * Aᵀ + Q - P * (Cᵀ * C) * P

theorem covariance_excess (A Q P V : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix n p ℝ) (hP : Pᵀ = P) :
    actualCovarianceRhs A Q C K V - riccatiRhs A Q C P =
      errorDrift A C K * (V - P) + (V - P) * (errorDrift A C K)ᵀ +
        (K - P * Cᵀ) * (K - P * Cᵀ)ᵀ := by
  simp only [actualCovarianceRhs, riccatiRhs, errorDrift, transpose_sub, transpose_mul,
    transpose_transpose, hP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel_nf

theorem mixed_riccati_error (A Q P X R : Matrix n n ℝ) (C : Matrix p n ℝ)
    (hP : Pᵀ = P) :
    (riccatiRhs A Q C X + R) - riccatiRhs A Q C P =
      errorDrift A C (X * Cᵀ) * (X - P) +
        (X - P) * (errorDrift A C (P * Cᵀ))ᵀ + R := by
  simp only [riccatiRhs, errorDrift, transpose_sub, transpose_mul,
    transpose_transpose, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel_nf

theorem approximate_drift_riccati_error (A Q P X R : Matrix n n ℝ) (C : Matrix p n ℝ)
    (hX : Xᵀ = X) :
    (riccatiRhs A Q C X + R) - riccatiRhs A Q C P =
      errorDrift A C (X * Cᵀ) * (X - P) +
        (X - P) * (errorDrift A C (X * Cᵀ))ᵀ +
        (X - P) * (Cᵀ * C) * (X - P) + R := by
  simp only [riccatiRhs, errorDrift, transpose_sub, transpose_mul,
    transpose_transpose, hX, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel_nf

variable {r q : Type*} [Fintype r] [Fintype q]

/-- Product-rule expansion of the lifted reduced Riccati residual. -/
theorem lifted_residual (A : Matrix n n ℝ) (C : Matrix p n ℝ) (G : Matrix n q ℝ)
    (U Udot : Matrix n r ℝ) (P : Matrix r r ℝ) (GU : Matrix r q ℝ) :
    let Ar := Uᵀ * A * U
    let Cr := C * U
    let W := Udot - (A * U - U * Ar)
    let X := U * P * Uᵀ
    Udot * P * Uᵀ + U * riccatiRhs Ar (GU * GUᵀ) Cr P * Uᵀ + U * P * Udotᵀ -
        riccatiRhs A (G * Gᵀ) C X =
      W * P * Uᵀ + U * P * Wᵀ + U * GU * GUᵀ * Uᵀ - G * Gᵀ := by
  simp only [riccatiRhs, transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel_nf

end LowRankFiltering
