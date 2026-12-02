import WignerDilation.OperatorProofs.GUEColumnElimination
import Mathlib.Data.Matrix.Block

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- Fix the first index and retain the original order of the trailing ones. -/
def firstIndexEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (u | i) <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

@[simp] theorem firstIndexEquiv_inl {n : ℕ} (u : Unit) :
    firstIndexEquiv n (.inl u) = 0 := rfl
@[simp] theorem firstIndexEquiv_inr {n : ℕ} (i : Fin n) :
    firstIndexEquiv n (.inr i) = i.succ := rfl

variable {n : ℕ}

/-- One complex column viewed as a rectangular matrix. -/
def unitColumn (v : Fin n → ℂ) : Matrix (Fin n) Unit ℂ := Matrix.of fun i _ ↦ v i

private theorem mul_unitColumn (Q : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Q * unitColumn v = unitColumn (Q *ᵥ v) := by
  ext i j
  rfl

/-- The block decomposition of any Hermitian input with first entry singled out. -/
theorem hermitian_firstIndex_block {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) :
    A.submatrix (firstIndexEquiv n) (firstIndexEquiv n) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ A 0 0)
        (unitColumn (fun i ↦ A i.succ 0))ᴴ
        (unitColumn (fun i ↦ A i.succ 0)) (A.submatrix Fin.succ Fin.succ) := by
  have hH (i : Fin n) : star (A i.succ 0) = A 0 i.succ := by
    exact congrFun (congrFun hA 0) i.succ
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, unitColumn, hH]

/-- A rotation of just the trailing block fixes the first basis vector. -/
def extendColumnRotation (Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 Q

theorem extendColumnRotation_unitary (Q : Matrix (Fin n) (Fin n) ℂ)
    (hL : Qᴴ * Q = 1) (hR : Q * Qᴴ = 1) :
    (extendColumnRotation Q)ᴴ * extendColumnRotation Q = 1 ∧
      extendColumnRotation Q * (extendColumnRotation Q)ᴴ = 1 := by
  simp [extendColumnRotation, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one, hL, hR]

/-- The exact effect of block-diagonal conjugation on the actual Hermitian
matrix, including the change of first column and full trailing block. -/
theorem extendColumnRotation_conjugates
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    extendColumnRotation Q *
        A.submatrix (firstIndexEquiv n) (firstIndexEquiv n) * (extendColumnRotation Q)ᴴ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ A 0 0)
        (unitColumn (Q *ᵥ (fun i ↦ A i.succ 0)))ᴴ
        (unitColumn (Q *ᵥ (fun i ↦ A i.succ 0)))
        (Q * A.submatrix Fin.succ Fin.succ * Qᴴ) := by
  rw [hermitian_firstIndex_block hA]
  simp [extendColumnRotation, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    mul_unitColumn, ← Matrix.conjTranspose_mul]

end

end WignerDilation.OperatorProofs
