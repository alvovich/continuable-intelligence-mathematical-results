import WignerDilation.OperatorProofs.BosonAlgebra
import WignerDilation.OperatorProofs.FiniteKroneckerNorm

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The annihilator column and its compressed number operator -/

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace WignerDilation.OperatorProofs

variable {ι I U V : Type*} [Fintype ι] [Fintype I] [Fintype U] [DecidableEq I]

/-- Stack the individual annihilators, leaving the finite matrix coordinate unchanged. -/
def cutoffAnnihilatorColumn (ann : ι → Matrix U V ℂ) :
    Matrix ((ι × I) × U) (I × V) ℂ :=
  Matrix.of fun a b => if a.1.2 = b.1 then ann a.1.1 a.2 b.2 else 0

/-- The scalar block of a matrix with one extra pair of labels. -/
def coefficientSlice (C : Matrix (ι × I) (ι × I) ℂ) (i j : ι) : Matrix I I ℂ :=
  Matrix.of fun x y => C (i, x) (j, y)

private theorem err_mul_annColumn [DecidableEq U] (C : Matrix (ι × I) (ι × I) ℂ)
    (ann : ι → Matrix U V ℂ) (i : ι) (x y : I) (u : U) (v : V) :
    (((C ⊗ₖ (1 : Matrix U U ℂ)) * cutoffAnnihilatorColumn ann :
        Matrix ((ι × I) × U) (I × V) ℂ) ((i, x), u) (y, v)) =
      ∑ j, C (i, x) (j, y) * ann j u v := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    cutoffAnnihilatorColumn, Matrix.of_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro w _ he
      simp [Ne.symm he]
    · simp
  · intro z _ he
    simp [he]
  · simp

/-- Block covariance amplification gives the exact crossed annihilator contribution. -/
theorem cutoffAnnihilatorColumn_block_pullback [DecidableEq U]
    (C : Matrix (ι × I) (ι × I) ℂ) (ann : ι → Matrix U V ℂ) :
    (cutoffAnnihilatorColumn (I := I) ann)ᴴ * (C ⊗ₖ (1 : Matrix U U ℂ)) *
      cutoffAnnihilatorColumn ann =
      ∑ i, ∑ j, coefficientSlice C i j ⊗ₖ ((ann i)ᴴ * ann j) := by
  rw [Matrix.mul_assoc]
  ext a b
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp_rw [err_mul_annColumn C ann]
  simp only [cutoffAnnihilatorColumn, coefficientSlice, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single x]
  · simp only [if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · intro z _ different
    simp [different]
  · simp

/-- The Gram matrix of the cutoff column is the actual cutoff number operator. -/
theorem cutoffAnnihilatorColumn_gram (ann : ι → Matrix U V ℂ) :
    (cutoffAnnihilatorColumn (I := I) ann)ᴴ * cutoffAnnihilatorColumn ann =
      (1 : Matrix I I ℂ) ⊗ₖ (∑ i, (ann i)ᴴ * ann i) := by
  classical
  have h := cutoffAnnihilatorColumn_block_pullback
    (1 : Matrix (ι × I) (ι × I) ℂ) ann
  rw [Matrix.one_kronecker_one, Matrix.mul_one] at h
  rw [h]
  have blocks (i j : ι) :
      coefficientSlice (1 : Matrix (ι × I) (ι × I) ℂ) i j =
        if i = j then (1 : Matrix I I ℂ) else 0 := by
    ext x y
    by_cases eq : i = j <;> simp [coefficientSlice, eq, Matrix.one_apply, Prod.ext_iff]
  have gather : (1 : Matrix I I ℂ) ⊗ₖ (∑ i, (ann i)ᴴ * ann i) =
      ∑ i, (1 : Matrix I I ℂ) ⊗ₖ ((ann i)ᴴ * ann i) := by
    ext a b
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [gather]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [blocks]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ different
    simp [Ne.symm different]
  · simp

end WignerDilation.OperatorProofs
