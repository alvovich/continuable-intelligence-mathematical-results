import WignerDilation.OperatorProofs.PencilMaps
import WignerDilation.OperatorProofs.FockVacuumFunctional
import WignerDilation.OperatorProofs.MatrixWordSum

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix ContinuousLinearMap
open scoped BigOperators InnerProductSpace CStarAlgebra

variable {d k : ℕ}

noncomputable section

/-- A scalar matrix tensor an operator, expressed in the original amplification. -/
private def fockCoefficientTensor (C : Matrix (Fin k) (Fin k) ℂ)
    (U : FockOperator (Fin d)) : CStarMatrix (Fin k) (Fin k) (FockOperator (Fin d)) :=
  CStarMatrix.ofMatrix fun i j ↦ C i j • U

private theorem fockCoefficientTensor_mul (C D : Matrix (Fin k) (Fin k) ℂ)
    (U V : FockOperator (Fin d)) :
    fockCoefficientTensor C U * fockCoefficientTensor D V =
      fockCoefficientTensor (C * D) (U * V) := by
  apply CStarMatrix.ext
  intro i j
  change (∑ z, (C i z • U) * (D z j • V)) =
    (∑ z, C i z * D z j) • (U * V)
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem fockCoefficientTensor_one :
    fockCoefficientTensor (1 : Matrix (Fin k) (Fin k) ℂ)
      (1 : FockOperator (Fin d)) = 1 := by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.one_apply]
  change (1 : Matrix (Fin k) (Fin k) ℂ) i j • (1 : FockOperator (Fin d)) = _
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem fockCoefficientTensor_listProd {p : ℕ}
    (X : Fin p → Matrix (Fin k) (Fin k) ℂ) (Y : Fin p → FockOperator (Fin d)) :
    (List.ofFn fun j ↦ fockCoefficientTensor (X j) (Y j)).prod =
      fockCoefficientTensor (List.ofFn X).prod (List.ofFn Y).prod := by
  induction p with
  | zero => simp only [List.ofFn_zero, List.prod_nil, fockCoefficientTensor_one]
  | succ p ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, fockCoefficientTensor_mul]

private theorem fockMatrixVacuumFunctional_tensor (C : Matrix (Fin k) (Fin k) ℂ)
    (U : FockOperator (Fin d)) :
    fockMatrixVacuumFunctional (fockCoefficientTensor C U) =
      (Matrix.trace C * ⟪vacuumVector, U vacuumVector⟫_ℂ).re / (k : ℝ) := by
  change (∑ i : Fin k, (⟪vacuumVector, (C i i • U) vacuumVector⟫_ℂ).re) / (k : ℝ) = _
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Complex.re_sum,
    _root_.smul_apply,
    inner_smul_right_eq_smul, smul_eq_mul]

/-- The exact affine free pencil moment with the same ordered deterministic words
as its finite Gaussian counterpart. -/
theorem fockMatrixVacuumFunctional_affine_pencil_pow
    (C : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ) (p : ℕ) :
    let funOp : Option (Fin d) → FockOperator (Fin d) := fun j ↦ j.elim 1 semicircular
    fockMatrixVacuumFunctional ((affineMatrixPencil semicircular C) ^ p) =
      ∑ c : Fin p → Option (Fin d),
        (Matrix.trace (List.ofFn fun j ↦ C (c j)).prod *
          ⟪vacuumVector, ((List.ofFn fun j ↦ funOp (c j)).prod) vacuumVector⟫_ℂ).re / (k : ℝ) := by
  dsimp only
  let funOp : Option (Fin d) → FockOperator (Fin d) := fun j ↦ j.elim 1 semicircular
  have hp : affineMatrixPencil semicircular C = ∑ j, fockCoefficientTensor (C j) (funOp j) := by
    apply CStarMatrix.ext
    intro a b
    rw [affineMatrixPencil_apply, Fintype.sum_option, CStarMatrix.add_apply]
    change C none a b • (1 : FockOperator (Fin d)) + (∑ i, C (some i) a b • semicircular i) =
      C none a b • 1 + (∑ i, fun a b ↦ C (some i) a b • semicircular i) a b
    congr 1
    exact (Matrix.sum_apply (s := Finset.univ)
      (g := fun i a b ↦ C (some i) a b • semicircular i) (i := a) (j := b)).symm
  rw [hp, sum_pow_eq_sum_ofFn_prod, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [fockCoefficientTensor_listProd, fockMatrixVacuumFunctional_tensor]

end

end WignerDilation.OperatorProofs
