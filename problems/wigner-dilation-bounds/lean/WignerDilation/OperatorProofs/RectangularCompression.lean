import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Composition

/-! # Positivity of finite compressions and flattened matrix amplifications -/

namespace WignerDilation.OperatorProofs

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {I J : Type*} [Fintype I] [Fintype J]

theorem rectangular_gram_nonneg [Nonempty J] (B : CStarMatrix I J A) :
    0 ≤ (B.conjTranspose * B : CStarMatrix J J A) := by
  classical
  let j₀ : J := Classical.choice inferInstance
  let row (i : I) : CStarMatrix J J A :=
    CStarMatrix.ofMatrix fun u v => if u = j₀ then B i v else 0
  have hEq : (B.conjTranspose * B : CStarMatrix J J A) = ∑ k, star (row k) * row k := by
    ext u v
    change (∑ k, star (B k u) * B k v) =
      (∑ k, (CStarMatrix.ofMatrix.symm (star (row k) * row k))) u v
    simp only [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change star (B k u) * B k v =
      ∑ j, (star (row k)) u j * (row k) j v
    change star (B k u) * B k v =
      ∑ j, star (if j = j₀ then B k u else 0) * (if j = j₀ then B k v else 0)
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hEq]
  exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _

theorem rectangular_compress_nonneg [Nonempty J]
    {M : CStarMatrix I I A} (hM : 0 ≤ M) (B : CStarMatrix I J A) :
    0 ≤ (B.conjTranspose * M * B : CStarMatrix J J A) := by
  refine AddSubmonoid.closure_induction
    (motive := fun U _ => 0 ≤ (B.conjTranspose * U * B : CStarMatrix J J A)) ?_ ?_ ?_
    (StarOrderedRing.nonneg_iff.mp hM)
  · rintro _ ⟨D, rfl⟩
    let B₀ := CStarMatrix.ofMatrix.symm B
    let D₀ := CStarMatrix.ofMatrix.symm D
    change 0 ≤ (CStarMatrix.ofMatrix (B₀ᴴ * (D₀ᴴ * D₀) * B₀) : CStarMatrix J J A)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (B₀ᴴ * D₀ᴴ), ← Matrix.conjTranspose_mul]
    exact rectangular_gram_nonneg (D * B)
  · simp
  · intro X Y _ _ hX hY
    rw [CStarMatrix.mul_add, CStarMatrix.add_mul]
    exact add_nonneg hX hY

/-- Flatten the entry and block coordinates without moving or conjugating them. -/
def flattenBlocks (M : CStarMatrix I I (Matrix J J ℂ)) : Matrix (I × J) (I × J) ℂ :=
  Matrix.comp I I J J ℂ (CStarMatrix.ofMatrix.symm M)

private theorem flattenBlocks_mul (M N : CStarMatrix I I (Matrix J J ℂ)) :
    flattenBlocks (M * N) = flattenBlocks M * flattenBlocks N :=
  (Matrix.compRingEquiv I J ℂ).map_mul _ _

omit [Fintype I] [Fintype J] in
private theorem flattenBlocks_star (M : CStarMatrix I I (Matrix J J ℂ)) :
    flattenBlocks (star M) = star (flattenBlocks M) := rfl

private def unflattenBlocks (M : Matrix (I × J) (I × J) ℂ) :
    CStarMatrix I I (Matrix J J ℂ) :=
  CStarMatrix.ofMatrix ((Matrix.comp I I J J ℂ).symm M)

private theorem unflattenBlocks_mul (M N : Matrix (I × J) (I × J) ℂ) :
    unflattenBlocks (M * N) = unflattenBlocks M * unflattenBlocks N :=
  (Matrix.compRingEquiv I J ℂ).symm.map_mul _ _

omit [Fintype I] [Fintype J] in
private theorem unflattenBlocks_star (M : Matrix (I × J) (I × J) ℂ) :
    unflattenBlocks (star M) = star (unflattenBlocks M) := rfl

variable [DecidableEq J]

private theorem flattenBlocks_nonneg (M : CStarMatrix I I (Matrix J J ℂ)) (hM : 0 ≤ M) :
    0 ≤ flattenBlocks M := by
  refine AddSubmonoid.closure_induction (motive := fun U _ => 0 ≤ flattenBlocks U) ?_ ?_ ?_
    (StarOrderedRing.nonneg_iff.mp hM)
  · rintro _ ⟨D, rfl⟩
    rw [flattenBlocks_mul, flattenBlocks_star]
    exact star_mul_self_nonneg _
  · exact le_rfl
  · intro X Y _ _ hX hY
    exact add_nonneg hX hY

private theorem unflattenBlocks_nonneg (M : Matrix (I × J) (I × J) ℂ) (hM : 0 ≤ M) :
    0 ≤ unflattenBlocks M := by
  refine AddSubmonoid.closure_induction (motive := fun U _ => 0 ≤ unflattenBlocks U) ?_ ?_ ?_
    (StarOrderedRing.nonneg_iff.mp hM)
  · rintro _ ⟨D, rfl⟩
    rw [unflattenBlocks_mul, unflattenBlocks_star]
    exact star_mul_self_nonneg _
  · exact le_rfl
  · intro X Y _ _ hX hY
    exact add_nonneg hX hY

/-- Positivity of a scalar block matrix is equivalent to positivity of the flattened matrix. -/
theorem block_nonneg_iff_flatten_posSemidef (M : CStarMatrix I I (Matrix J J ℂ)) :
    0 ≤ M ↔ (flattenBlocks M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact ⟨flattenBlocks_nonneg M, unflattenBlocks_nonneg (flattenBlocks M)⟩

end WignerDilation.OperatorProofs
