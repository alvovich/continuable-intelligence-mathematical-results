import WignerDilation.OperatorProofs.FockVacuumBlocks

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The exact vacuum Schur equation of the affine free pencil -/

open ContinuousLinearMap Matrix Finset
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra Matrix

namespace WignerDilation.OperatorProofs

variable {d k : ℕ}

/-- This is the actual affine pencil on the original left word Fock family. -/
noncomputable def fockAffinePencil (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) : AmplifiedFock (Fin d) k :=
  affineMatrixPencil semicircular (fun | none => C | some i => A i)

theorem fockAffinePencil_apply (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    fockAffinePencil C A a b = C a b • (1 : FockOperator (Fin d)) +
      ∑ i, A i a b • semicircular i := rfl

theorem fockAffinePencil_selfAdjoint {C : Matrix (Fin k) (Fin k) ℂ}
    {A : Fin d → Matrix (Fin k) (Fin k) ℂ} (hC : C.IsHermitian)
    (hA : ∀ i, (A i).IsHermitian) : IsSelfAdjoint (fockAffinePencil C A) := by
  let coeff : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ
    | none => C
    | some i => A i
  have self : IsSelfAdjoint coeff := by
    funext i
    cases i with
    | none => exact hC.eq
    | some j => exact (hA j).eq
  have s (i : Fin d) : IsSelfAdjoint (semicircular i) := by
    simp [IsSelfAdjoint, semicircular, add_comm]
  change star (affineMatrixPencil semicircular coeff) = affineMatrixPencil semicircular coeff
  rw [← affineMatrixPencil_star s, self.star_eq]

private theorem fockAffinePencil_annihilator_comm (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (i : Fin d) :
    fockMatrixDiagonal (annihilateRight i) * fockAffinePencil C A =
      fockAffinePencil C A * fockMatrixDiagonal (annihilateRight i) +
        scalarTensor (A i) vacuumProjection := by
  apply CStarMatrix.ext
  intro a b
  simp only [CStarMatrix.add_apply, fockMatrixDiagonal_left, fockMatrixDiagonal_right,
    fockAffinePencil_apply, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_sum,
    sum_mul, one_mul, mul_one, annihilateRight_semicircular, smul_add, Finset.sum_add_distrib]
  have eq (j : Fin d) :
      A j a b • (if i = j then (vacuumProjection : FockOperator (Fin d)) else 0) =
        if j = i then A i a b • vacuumProjection else 0 := by
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [eq]
  rw [Finset.sum_ite_eq', if_pos (mem_univ i)]
  change _ = _ + A i a b • (vacuumProjection : FockOperator (Fin d))
  abel

private theorem commute_inverse_rankOne {R : Type*} [Ring R] (P S Q M : R)
    (ps : P * S = 1) (sp : S * P = 1) (h : P * Q = Q * P + M) :
    Q * S = S * Q + S * M * S := by
  calc
    Q * S = S * (P * Q) * S := by rw [← mul_assoc S, sp, one_mul]
    _ = _ := by
      rw [h, mul_add, add_mul, ← mul_assoc S Q P, mul_assoc (S * Q), ps, mul_one]

private theorem fockVacuumBlock_annihilator_resolvent (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (r : ℝ) (R : AmplifiedFock (Fin d) k)
    (pr : (algebraMap ℝ (AmplifiedFock (Fin d) k) r - fockAffinePencil C A) * R = 1)
    (rp : R * (algebraMap ℝ (AmplifiedFock (Fin d) k) r - fockAffinePencil C A) = 1)
    (i : Fin d) :
    fockVacuumBlock (fockMatrixDiagonal (annihilateRight i) * R) =
      fockVacuumBlock R * A i * fockVacuumBlock R := by
  let P := algebraMap ℝ (AmplifiedFock (Fin d) k) r - fockAffinePencil C A
  let Q : AmplifiedFock (Fin d) k := fockMatrixDiagonal (annihilateRight i)
  let M : AmplifiedFock (Fin d) k := scalarTensor (A i) vacuumProjection
  have h : P * Q = Q * P + M := by
    have comm : Q * fockAffinePencil C A = fockAffinePencil C A * Q + M :=
      fockAffinePencil_annihilator_comm C A i
    have sc : Q * algebraMap ℝ (AmplifiedFock (Fin d) k) r =
        algebraMap ℝ (AmplifiedFock (Fin d) k) r * Q :=
      (Algebra.commutes r Q).symm
    dsimp only [P]
    rw [sub_mul, mul_sub, comm, sc]
    abel
  have identity := commute_inverse_rankOne P R Q M pr rp h
  rw [identity, map_add]
  change fockVacuumBlock (R * fockMatrixDiagonal (annihilateRight i)) +
    fockVacuumBlock (R * scalarTensor (A i) vacuumProjection * R) = _
  rw [fockVacuumBlock_mul_annihilateRight, zero_add, fockVacuumBlock_rankOne]

private theorem vacuumCoord_semicircular (i : Fin d) (S : FockOperator (Fin d)) :
    fockVacuumCoord (semicircular i * S) =
      fockVacuumCoord (annihilateRight i * S) := by
  change semicircular i (S vacuumVector) [] = annihilateRight i (S vacuumVector) []
  rw [semicircular_nil, annihilateRight_apply, List.nil_append]

private theorem fockVacuumBlock_fockAffinePencil_left (C : Matrix (Fin k) (Fin k) ℂ)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (R : AmplifiedFock (Fin d) k) :
    fockVacuumBlock (fockAffinePencil C A * R) = C * fockVacuumBlock R +
      ∑ i, A i * fockVacuumBlock (fockMatrixDiagonal (annihilateRight i) * R) := by
  ext a b
  change fockVacuumCoord ((fockAffinePencil C A * R : AmplifiedFock (Fin d) k) a b) = _
  simp only [CStarMatrix.mul_apply, fockAffinePencil_apply, add_mul, smul_mul_assoc,
    one_mul, sum_mul, map_sum, map_add, map_smul, smul_eq_mul, vacuumCoord_semicircular]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply]
  have eta (i : Fin d) (j : Fin k) :
      fockVacuumBlock (fockMatrixDiagonal (annihilateRight i) * R) j b =
        fockVacuumCoord (annihilateRight i * R j b) :=
    congrArg fockVacuumCoord (fockMatrixDiagonal_left (annihilateRight i) R j b)
  simp_rw [eta, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

set_option maxHeartbeats 600000 in
-- Completing the amplified resolvent proof reduces nested matrix and Fock instances.
/-- The vacuum inverse gives a matrix weight whose Schur complement is
exactly the chosen r above the free pencil norm. -/
theorem fockAffinePencil_vacuum_weight {C : Matrix (Fin k) (Fin k) ℂ}
    {A : Fin d → Matrix (Fin k) (Fin k) ℂ} (hC : C.IsHermitian)
    (hA : ∀ i, (A i).IsHermitian) {r : ℝ} (hr : ‖fockAffinePencil C A‖ < r) :
    ∃ Z D : Matrix (Fin k) (Fin k) ℂ, Z.PosSemidef ∧ D.IsHermitian ∧
      Z * D = 1 ∧ D * Z = 1 ∧
      D + C + (∑ i, A i * Z * A i) = r • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  let H := fockAffinePencil C A
  obtain ⟨R, pos, pr, rp⟩ := positive_inverse_of_norm_lt (fockAffinePencil_selfAdjoint hC hA) hr
  let Z := fockVacuumBlock R
  let S := ∑ i, A i * Z * A i
  let D := r • (1 : Matrix (Fin k) (Fin k) ℂ) - C - S
  have hZ : Z.PosSemidef := fockVacuumBlock_pos pos
  have hS : S.IsHermitian := by
    change star (∑ i, A i * Z * A i) = _
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : (A i * Z * A i).PosSemidef := by
      simpa only [(hA i).eq] using hZ.conjTranspose_mul_mul_same (A i)
    exact h.isHermitian.eq
  have hD : D.IsHermitian :=
    ((Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint r)).sub hC).sub hS
  have eq := congrArg (fockVacuumBlock : AmplifiedFock (Fin d) k →ₗ[ℂ]
    Matrix (Fin k) (Fin k) ℂ) pr
  rw [sub_mul, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.map_smul_of_tower, fockVacuumBlock_fockAffinePencil_left,
    fockVacuumBlock_one] at eq
  simp_rw [fockVacuumBlock_annihilator_resolvent C A r R pr rp] at eq
  have simplify : D * Z = r • Z - (C * Z + ∑ i, A i * (Z * A i * Z)) := by
    dsimp only [D, S]
    rw [Matrix.sub_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
    abel
  have inv : D * Z = 1 := simplify.trans eq
  have back := congrArg Matrix.conjTranspose inv
  rw [Matrix.conjTranspose_mul, hD.eq, hZ.isHermitian.eq, Matrix.conjTranspose_one] at back
  refine ⟨Z, D, hZ, hD, back, inv, ?_⟩
  dsimp only [D, S]
  abel

end WignerDilation.OperatorProofs
