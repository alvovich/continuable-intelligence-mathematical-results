import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-! # A weighted square on rectangular compressions -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

variable {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]

/-- Complete the square for a creator and the inclusion of the smaller cutoff space. -/
theorem weightedYoung_compression (E L : Matrix m n ℂ) (Z D : Matrix m m ℂ)
    (hZ : Z.PosSemidef) (hD : D.IsHermitian) (zd : Z * D = 1) (dz : D * Z = 1) :
    Eᴴ * L + Lᴴ * E ≤ Eᴴ * D * E + Lᴴ * Z * L := by
  rw [Matrix.le_iff]
  have h := hZ.conjTranspose_mul_mul_same (L - D * E)
  have eq : (L - D * E)ᴴ * Z * (L - D * E) =
      Eᴴ * D * E + Lᴴ * Z * L - (Eᴴ * L + Lᴴ * E) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hD.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    have a : Lᴴ * Z * (D * E) = Lᴴ * E := by
      rw [Matrix.mul_assoc Lᴴ Z (D * E), ← Matrix.mul_assoc Z D E, zd, Matrix.one_mul]
    have b : Eᴴ * D * Z * L = Eᴴ * L := by
      rw [Matrix.mul_assoc Eᴴ D Z, dz, Matrix.mul_one]
    have c : Eᴴ * D * Z * (D * E) = Eᴴ * D * E := by
      rw [Matrix.mul_assoc Eᴴ D Z, dz, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [a, b, c]
    abel
  exact eq ▸ h

end WignerDilation.OperatorProofs
