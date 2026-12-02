import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Executable common denominator normalization for LP data

Mathlib's `Matrix.den` and `Matrix.num` own the normalization algebra. Packing
all input coefficients in one matrix makes its positive scale common to rows,
right sides and objective; the integer output is tabulated once.
-/

namespace RationalFeasibility.PathFollowing.FreeInput

open Matrix

variable {m n : ℕ}

/-- Pack the objective in row zero, the right sides in column zero, and the matrix in the block. -/
def packedData (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ :=
  Fin.cases (Fin.cases 0 c) (fun i => Fin.cases (b i) (A i))

/-- A computed integer input with the exact positive scaling identities. -/
structure Normalized (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ) where
  scale : ℚ
  positive : 0 < scale
  matrix : Matrix (Fin m) (Fin n) ℤ
  bound : Fin m → ℤ
  cost : Fin n → ℤ
  matrix_eq : ∀ i j, (matrix i j : ℚ) = scale * A i j
  bound_eq : ∀ i, (bound i : ℚ) = scale * b i
  cost_eq : ∀ j, (cost j : ℚ) = scale * c j

/-- Normalize using Mathlib's denominator and numerator, with explicit finite tabulation. -/
def normalize (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ) :
    Normalized A b c :=
  let D := (packedData A b c).den
  let entries := Vector.ofFn (fun i => Vector.ofFn
    (fun j => ((D : ℚ) * packedData A b c i j).num))
  have hD : (0 : ℚ) < D := by
    exact_mod_cast Nat.pos_of_ne_zero (packedData A b c).den_ne_zero
  have he : ∀ i j, (((D : ℚ) * packedData A b c i j).num : ℚ) =
      (D : ℚ) * packedData A b c i j := by
    intro i j
    have h := (div_eq_iff hD.ne').mp (Matrix.num_div_den (packedData A b c) i j)
    simpa only [Matrix.num, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using h
  { scale := D
    positive := hD
    matrix := fun i j => entries[i.succ.val][j.succ.val]
    bound := fun i => entries[i.succ.val][0]
    cost := fun j => entries[0][j.succ.val]
    matrix_eq := fun i j => by simpa [entries, packedData] using he i.succ j.succ
    bound_eq := fun i => by simpa [entries, packedData] using he i.succ 0
    cost_eq := fun j => by simpa [entries, packedData] using he 0 j.succ }

end RationalFeasibility.PathFollowing.FreeInput
