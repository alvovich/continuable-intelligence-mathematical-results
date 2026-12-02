import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# A split integral lattice from unit triangular coordinates
-/

open Matrix

namespace SparseMomentExtension

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι]

/-- Integer linear combination of a finite row family. -/
def rowSynthesis (row : ι → κ → ℤ) : (ι → ℤ) →ₗ[ℤ] (κ → ℤ) :=
  (Matrix.of fun j i ↦ row i j).mulVecLin

omit [LinearOrder ι] in
theorem rowSynthesis_eq_sum (row : ι → κ → ℤ) (x : ι → ℤ) :
    rowSynthesis row x = ∑ i, x i • row i := by
  ext j
  simp [rowSynthesis, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Read only the selected pivot coordinates. -/
def restrictCoordinates (pivot : ι → κ) : (κ → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun v i := v (pivot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rows whose selected coordinates make a unit lower triangular matrix generate a
direct summand of the integer coordinate lattice. The coefficient retraction is also
exhibited so that a character on the row lattice can be extended. -/
theorem rowSynthesis_split_of_unitTriangular (row : ι → κ → ℤ) (pivot : ι → κ)
    (hdiag : ∀ i, row i (pivot i) = 1)
    (htri : ∀ i j, j < i → row i (pivot j) = 0) :
    ∃ r : (κ → ℤ) →ₗ[ℤ] (ι → ℤ), Function.LeftInverse r (rowSynthesis row) ∧
      ∃ q : Submodule ℤ (κ → ℤ), IsCompl (rowSynthesis row).range q := by
  let A : Matrix ι ι ℤ := Matrix.of fun j i ↦ row i (pivot j)
  have hA : A.IsLowerTriangular := fun i j h => htri j i h
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    simp [A, hdiag]
  let r := (A⁻¹).mulVecLin.comp (restrictCoordinates pivot)
  have hrl : Function.LeftInverse r (rowSynthesis row) := by
    intro c
    change (A⁻¹).mulVec (A.mulVec c) = c
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  refine ⟨r, hrl, ?_⟩
  let B := rowSynthesis row
  let q := B.rangeRestrict.comp r
  have hq (v : B.range) : q v = v := by
    apply Subtype.ext
    change B (r v.val) = v.val
    obtain ⟨c, hc⟩ := v.property
    rw [← hc, hrl c]
  exact ⟨q.ker, LinearMap.isCompl_of_proj hq⟩

end SparseMomentExtension
