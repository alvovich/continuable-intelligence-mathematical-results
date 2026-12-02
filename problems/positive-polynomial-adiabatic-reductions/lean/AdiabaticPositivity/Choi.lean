import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

namespace AdiabaticPositivity

open Matrix
open scoped MatrixOrder ComplexOrder

variable {m n k : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]

/-- Unnormalized input-first Choi coordinates, including rectangular maps. -/
def choi (U : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun i j => U (Matrix.single i.1 j.1 1) i.2 j.2

/-- Reset to a given matrix with weight given by the input trace. -/
def resetMap (σ : Matrix n n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (Matrix.traceLinearMap m ℂ ℂ).smulRight σ

theorem choi_reset {σ : Matrix n n ℂ} (r : ℂ) (hσ : σ = r • 1) :
    choi (resetMap σ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) = r • 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hac : a = c
  · subst c
    simp [choi, resetMap, hσ, Matrix.one_apply]
  · simp [choi, resetMap, hσ, Matrix.one_apply, hac]

omit [DecidableEq m] [DecidableEq n] in
theorem resetMap_trace [Fintype n] {σ : Matrix n n ℂ} (hσ : σ.trace = 1)
    (X : Matrix m m ℂ) : (resetMap σ X).trace = X.trace := by
  simp [resetMap, hσ]

omit [Fintype m] [DecidableEq n] in
theorem choi_sub (U V : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (U - V) = choi U - choi V := by
  ext
  rfl

/-- Coordinates of the unnormalized vectorized identity. -/
def omega : m × m → ℂ := fun i => (1 : Matrix m m ℂ) i.1 i.2

omit [Fintype m] [DecidableEq n] in
theorem choi_id :
    choi (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) =
      vecMulVec (omega : m × m → ℂ) (omega : m × m → ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hab : a = b <;>
    simp [choi, omega, Matrix.single_apply, Matrix.vecMulVec, Matrix.one_apply, hab]

omit [DecidableEq n] in
/-- Compression to orthonormal coordinates perpendicular to the vectorized identity. -/
theorem compressed_reset [DecidableEq k]
    (U : Matrix k (m × m) ℂ) (hU : U * Uᴴ = 1)
    (hΩ : U *ᵥ (omega : m × m → ℂ) = 0) (r : ℂ) :
    U * choi (resetMap (r • (1 : Matrix m m ℂ)) - LinearMap.id) * Uᴴ = r • 1 := by
  rw [choi_sub, choi_reset r rfl, choi_id, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, hU, Matrix.mul_vecMulVec, hΩ]
  simp

end AdiabaticPositivity
