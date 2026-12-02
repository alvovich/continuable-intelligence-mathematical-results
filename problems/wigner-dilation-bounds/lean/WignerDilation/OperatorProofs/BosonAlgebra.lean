import WignerDilation.OperatorProofs.WeightedComparison
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Exact normal ordering of the enlarged-cutoff matrix pencil -/

open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

variable {ι I U V : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype I] [Fintype U] [DecidableEq U] [DecidableEq V]

/-- The sum of the actual creator maps into the larger cutoff, with matrix coefficients. -/
def cutoffCreatorMatrix (B : ι → Matrix I I ℂ) (cre : ι → Matrix U V ℂ) :
    Matrix (I × U) (I × V) ℂ :=
  ∑ i, B i ⊗ₖ cre i

/-- The exact scalar covariance term follows directly from the compressed CCR. -/
theorem cutoffCreatorMatrix_normal_order
    (B : ι → Matrix I I ℂ) (self : ∀ i, (B i).IsHermitian)
    (cre ann : ι → Matrix U V ℂ) (Z : Matrix I I ℂ)
    (ccr : ∀ i j, (cre i)ᴴ * cre j = (ann j)ᴴ * ann i +
      if i = j then (1 : Matrix V V ℂ) else 0) :
    (cutoffCreatorMatrix B cre)ᴴ * (Z ⊗ₖ (1 : Matrix U U ℂ)) * cutoffCreatorMatrix B cre =
      (∑ i, B i * Z * B i) ⊗ₖ (1 : Matrix V V ℂ) +
        ∑ i, ∑ j, (B j * Z * B i) ⊗ₖ ((ann i)ᴴ * ann j) := by
  have expand :
      (cutoffCreatorMatrix B cre)ᴴ * (Z ⊗ₖ (1 : Matrix U U ℂ)) * cutoffCreatorMatrix B cre =
        ∑ i, ∑ j, (B i * Z * B j) ⊗ₖ ((cre i)ᴴ * cre j) := by
    unfold cutoffCreatorMatrix
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.conjTranspose_kronecker,
      fun i => (self i).eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have diagonal (i : ι) :
      (∑ j, (B i * Z * B j) ⊗ₖ (if i = j then (1 : Matrix V V ℂ) else 0)) =
        (B i * Z * B i) ⊗ₖ (1 : Matrix V V ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ different
      simp [Ne.symm different]
    · simp
  have gather :
      ∑ i, (B i * Z * B i) ⊗ₖ (1 : Matrix V V ℂ) =
        (∑ i, B i * Z * B i) ⊗ₖ (1 : Matrix V V ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [expand]
  simp_rw [ccr, Matrix.kronecker_add, Finset.sum_add_distrib, diagonal, gather]
  rw [add_comm]
  congr 1
  exact Finset.sum_comm

end WignerDilation.OperatorProofs
