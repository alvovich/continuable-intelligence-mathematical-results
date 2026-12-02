import WignerDilation.OperatorProofs.FockVacuumResolvent

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Vacuum compression of operator matrices on the actual Fock representation -/

open ContinuousLinearMap Matrix Finset
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped Matrix

namespace WignerDilation.OperatorProofs

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

noncomputable abbrev AmplifiedFock (ι : Type*) (k : ℕ) :=
  CStarMatrix (Fin k) (Fin k) (FockOperator ι)

noncomputable def fockVacuumCoord : FockOperator ι →ₗ[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : List ι => ℂ) 2 []).toLinearMap.comp
    (ContinuousLinearMap.apply ℂ (WordFock ι) vacuumVector).toLinearMap

@[simp] theorem fockVacuumCoord_apply (T : FockOperator ι) :
    fockVacuumCoord T = T vacuumVector [] := rfl

/-- Evaluation of each block at the actual vacuum. -/
noncomputable def fockVacuumBlock : AmplifiedFock ι k →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun R := Matrix.of fun a b => fockVacuumCoord (R a b)
  map_add' R S := by ext a b; exact map_add fockVacuumCoord _ _
  map_smul' t R := by ext a b; exact fockVacuumCoord.map_smul t _

@[simp] theorem fockVacuumBlock_apply (R : AmplifiedFock ι k) (a b : Fin k) :
    fockVacuumBlock R a b = (R a b) vacuumVector [] := rfl

/-- The unit survives vacuum compression. -/
@[simp] theorem fockVacuumBlock_one :
    fockVacuumBlock (1 : AmplifiedFock ι k) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [fockVacuumBlock_apply, vacuumVector]
  · simp [fockVacuumBlock_apply, h]

/-- Entrywise compression of a positive block operator is positive. -/
theorem fockVacuumBlock_pos {R : AmplifiedFock ι k} (hR : 0 ≤ R) :
    (fockVacuumBlock R).PosSemidef := by
  have h := matrix_vectorFunctional_pos (vacuumVector : WordFock ι) hR
  have e : Matrix.of (fun a b => vectorFunctional vacuumVector (R a b)) = fockVacuumBlock R := by
    ext a b
    change ⟪(lp.single 2 [] (1 : ℂ) : WordFock ι), (R a b) vacuumVector⟫_ℂ =
      (R a b) vacuumVector []
    rw [lp.inner_single_left]
    simp
  exact e ▸ h

/-- The same bounded operator on each coordinate of the matrix amplification. -/
noncomputable def fockMatrixDiagonal (T : FockOperator ι) : AmplifiedFock ι k :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ => T)

omit [DecidableEq ι] in
theorem fockMatrixDiagonal_left (T : FockOperator ι) (R : AmplifiedFock ι k) (a b : Fin k) :
    (fockMatrixDiagonal T * R : AmplifiedFock ι k) a b = T * R a b :=
  Matrix.diagonal_mul _ _ _ _

omit [DecidableEq ι] in
theorem fockMatrixDiagonal_right (T : FockOperator ι) (R : AmplifiedFock ι k) (a b : Fin k) :
    (R * fockMatrixDiagonal T : AmplifiedFock ι k) a b = R a b * T :=
  Matrix.mul_diagonal _ _ _ _

@[simp] theorem fockVacuumBlock_mul_annihilateRight (R : AmplifiedFock ι k) (i : ι) :
    fockVacuumBlock (R * fockMatrixDiagonal (annihilateRight i)) = 0 := by
  ext a b
  rw [fockVacuumBlock_apply, fockMatrixDiagonal_right]
  change (R a b) (annihilateRight i vacuumVector) [] = _
  rw [annihilateRight_vacuum, map_zero]
  rfl

private theorem vacuumProjection_eq_smul (x : WordFock ι) :
    vacuumProjection x = x [] • (vacuumVector : WordFock ι) := by
  apply lp.ext
  funext w
  rw [vacuumProjection_apply]
  by_cases e : w = []
  · subst w
    simp [vacuumVector]
  · simp [vacuumVector, e, lp.single_apply]

private theorem vacuumCoord_mul_vacuumProjection (T U : FockOperator ι) (z : ℂ) :
    fockVacuumCoord (T * (z • vacuumProjection) * U) =
      fockVacuumCoord T * z * fockVacuumCoord U := by
  change T (z • (vacuumProjection (U vacuumVector))) [] =
    T vacuumVector [] * z * U vacuumVector []
  rw [vacuumProjection_eq_smul, smul_smul, map_smul]
  change (z * U vacuumVector []) * T vacuumVector [] = _
  ring

/-- A rank-one vacuum insertion factors through the two vacuum blocks. -/
theorem fockVacuumBlock_rankOne (R S : AmplifiedFock ι k) (D : Matrix (Fin k) (Fin k) ℂ) :
    fockVacuumBlock (R * scalarTensor D vacuumProjection * S) =
      fockVacuumBlock R * D * fockVacuumBlock S := by
  ext a b
  change fockVacuumCoord ((R * scalarTensor D vacuumProjection * S : AmplifiedFock ι k) a b) =
    (fockVacuumBlock R * D * fockVacuumBlock S) a b
  simp only [CStarMatrix.mul_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact vacuumCoord_mul_vacuumProjection (R a v) (S u b) (D v u)

end WignerDilation.OperatorProofs
