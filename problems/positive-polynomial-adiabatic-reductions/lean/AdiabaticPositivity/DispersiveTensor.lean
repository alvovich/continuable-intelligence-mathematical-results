import AdiabaticPositivity.DispersiveResiduals
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Restriction of the fast-reset and tensor-coupled plant to its diagonal blocks -/

namespace AdiabaticPositivity

open Matrix

abbrev JointQubit := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Embedding the two fast-diagonal blocks in the joint matrix algebra. -/
def embedFastDiagonal (X : FastDiagonal) : JointQubit :=
  fun i j => if i.1 = j.1 then if i.1 = 0 then X.1 i.2 j.2 else X.2 i.2 j.2 else 0

/-- Partial trace over the fast qubit. -/
def traceFast (X : JointQubit) : Qubit :=
  fun i j => X (0,i) (0,j) + X (1,i) (1,j)

/-- The full joint dynamics uses the unit-rate reset to I/2 and the coupling t Z ⊗ Z. -/
noncomputable def dispersiveJointPlant (t : ℝ) (X : JointQubit) : JointQubit :=
  let H := t • Matrix.kronecker pauliZ pauliZ
  Matrix.kronecker ((1 / 2 : ℂ) • (1 : Qubit)) (traceFast X) - X +
    (-Complex.I) • (H * X - X * H)

private def jointPauliDiagonal (i : Fin 2 × Fin 2) : ℂ :=
  (if i.1 = 0 then 1 else -1) * (if i.2 = 0 then 1 else -1)

private theorem jointPauli_eq_diagonal :
    Matrix.kronecker pauliZ pauliZ = Matrix.diagonal jointPauliDiagonal := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.kronecker_apply, Matrix.diagonal, jointPauliDiagonal, pauliZ]

set_option maxHeartbeats 1400000 in
-- Each of the sixteen joint entries checks the concrete reset and commutator.
theorem dispersiveJointPlant_on_blocks (t : ℝ) (X : FastDiagonal) :
    dispersiveJointPlant t (embedFastDiagonal X) =
      embedFastDiagonal (dispersiveDiagonalPlant t X) := by
  have hd : t • Matrix.kronecker pauliZ pauliZ =
      Matrix.diagonal (fun i => t • jointPauliDiagonal i) := by
    rw [jointPauli_eq_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Matrix.diagonal_apply_ne]
  ext ⟨a,i⟩ ⟨b,j⟩
  unfold dispersiveJointPlant
  rw [hd]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [embedFastDiagonal, traceFast, jointPauliDiagonal,
      dispersiveDiagonalPlant, dispersiveT, Matrix.add_apply,
      Matrix.sub_apply, Complex.real_smul] <;> ring

end AdiabaticPositivity
