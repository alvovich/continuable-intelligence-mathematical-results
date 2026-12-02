import WignerDilation.OperatorProofs.ComplexFunctional
import WignerDilation.OperatorProofs.RectangularCompression
import WignerDilation.OperatorProofs.MatrixRanges
import Mathlib.Data.Matrix.Basis

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Extract a matrix-valued map from a functional on its matrix amplification -/

namespace WignerDilation.OperatorProofs

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type*} [CStarAlgebra A]
variable {I J : Type*} [DecidableEq J]

/-- Insert an algebra element in one matrix entry. -/
noncomputable def matrixEntryTensor (i j : J) : A →ₗ[ℂ] CStarMatrix J J A :=
  (CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap.comp (Matrix.singleLinearMap ℂ i j)

/-- The matrix-valued linear map represented by a functional on the amplification. -/
noncomputable def matrixFromFunctional (f : CStarMatrix J J A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] Matrix J J ℂ where
  toFun a := Matrix.of fun i j => f (matrixEntryTensor i j a)
  map_add' a b := by ext i j; simp
  map_smul' c a := by ext i j; simp

theorem matrixFromFunctional_apply (f : CStarMatrix J J A →ₗ[ℂ] ℂ)
    (a : A) (i j : J) :
    matrixFromFunctional f a i j = f (matrixEntryTensor i j a) := rfl

private theorem matrixEntryTensor_star (i j : J) (a : A) :
    matrixEntryTensor i j (star a) = star (matrixEntryTensor j i a) := by
  classical
  apply CStarMatrix.ext
  intro u v
  change Matrix.single i j (star a) u v = star (Matrix.single j i a v u)
  by_cases hu : i = u <;> by_cases hv : j = v <;>
    simp [hu, hv]

theorem matrixFromFunctional_star (f : CStarMatrix J J A →ₗ[ℂ] ℂ)
    (hf : ∀ x, f (star x) = star (f x)) (a : A) :
    matrixFromFunctional f (star a) = star (matrixFromFunctional f a) := by
  ext i j
  change f (matrixEntryTensor i j (star a)) = star (f (matrixEntryTensor j i a))
  exact (congrArg f (matrixEntryTensor_star i j a)).trans (hf _)

variable [Fintype J]

private theorem matrixEntryTensor_sum (M : CStarMatrix J J A) :
    (∑ i, ∑ j, matrixEntryTensor i j (M i j)) = M := by
  change CStarMatrix.ofMatrix (∑ i, ∑ j, Matrix.single i j (M i j)) = M
  exact congrArg CStarMatrix.ofMatrix
    (Matrix.sum_sum_single (CStarMatrix.ofMatrix.symm M))

/-- Evaluation is the sum of the corresponding diagonal-vector matrix entries. -/
theorem matrixFunctional_sum_entries (f : CStarMatrix J J A →ₗ[ℂ] ℂ)
    (M : CStarMatrix J J A) :
    f M = ∑ i, ∑ j, matrixFromFunctional f (M i j) i j := by
  calc
    f M = f (∑ i, ∑ j, matrixEntryTensor i j (M i j)) :=
      congrArg f (matrixEntryTensor_sum M).symm
    _ = _ := by simp only [map_sum, matrixFromFunctional_apply]

/-- The scalar coefficient inclusion into the ambient algebra. -/
def scalarColumn (v : I × J → ℂ) : CStarMatrix I J A :=
  CStarMatrix.ofMatrix fun i j => v (i, j) • (1 : A)

variable [Fintype I]

omit [DecidableEq J] [Fintype J] in
theorem scalar_compression_apply (M : CStarMatrix I I A) (v : I × J → ℂ) (i j : J) :
    ((scalarColumn v).conjTranspose * M * scalarColumn v : CStarMatrix J J A) i j =
      ∑ u, ∑ w, (star (v (u, i)) * v (w, j)) • M u w := by
  simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  change star (v (u, i) • (1 : A)) * M u w * (v (w, j) • (1 : A)) = _
  simp [star_smul, smul_smul, mul_comm (v (w, j))]

/-- Testing a flattened amplified map at a vector is exactly evaluation on
a scalar compression of the source block matrix. -/
theorem matrixFunctional_amplification_test (f : CStarMatrix J J A →ₗ[ℂ] ℂ)
    (M : CStarMatrix I I A) (v : I × J → ℂ) :
    star v ⬝ᵥ (flattenBlocks (M.map (matrixFromFunctional f)) *ᵥ v) =
      f ((scalarColumn v).conjTranspose * M * scalarColumn v) := by
  let T (u w : I) (i j : J) := (star (v (u, i)) * v (w, j)) • f (matrixEntryTensor i j (M u w))
  have hleft : star v ⬝ᵥ (flattenBlocks (M.map (matrixFromFunctional f)) *ᵥ v) =
      ∑ u, ∑ i, ∑ w, ∑ j, T u w i j := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    change star (v (u, i)) * (f (matrixEntryTensor i j (M u w)) * v (w, j)) = T u w i j
    dsimp only [T]
    simp only [smul_eq_mul]
    ring
  have hright : f ((scalarColumn v).conjTranspose * M * scalarColumn v) =
      ∑ i, ∑ j, ∑ u, ∑ w, T u w i j := by
    rw [matrixFunctional_sum_entries f]
    simp only [scalar_compression_apply, matrixFromFunctional_apply, map_sum, map_smul, T]
  rw [hleft, hright, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ u, ∑ w, ∑ j, T u w i j) = ∑ u, ∑ j, ∑ w, T u w i j := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end WignerDilation.OperatorProofs
