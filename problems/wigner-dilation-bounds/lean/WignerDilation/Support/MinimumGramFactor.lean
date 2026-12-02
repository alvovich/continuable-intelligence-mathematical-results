import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Minimum-row rectangular factors of positive matrices -/

namespace WignerDilation.Support.MinimumGramFactor

open scoped MatrixOrder ComplexOrder
open Matrix

noncomputable section

variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- A positive matrix has a Gram factor whose row count is its rank, even when singular or zero.
The construction restricts a standard positive factor to its actual range and uses orthonormal
coordinates there; it does not posit an already minimal realization. -/
theorem exists_minimum_factor (A : Matrix Q Q 𝕜) (hA : A.PosSemidef) :
    ∃ r : ℕ, r = A.rank ∧ ∃ C : Matrix (Fin r) Q 𝕜, C.conjTranspose * C = A := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let F := Matrix.toEuclideanLin B
  let T := F.rangeRestrict
  let e := EuclideanSpace.basisFun Q 𝕜
  let b := stdOrthonormalBasis 𝕜 F.range
  let C := LinearMap.toMatrix e.toBasis b.toBasis T
  have hT : T.adjoint.comp T = F.adjoint.comp F := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left 𝕜
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      T.adjoint_inner_right, F.adjoint_inner_right]
    rfl
  have hF : LinearMap.toMatrix e.toBasis e.toBasis F = B := by
    exact (Matrix.toLin e.toBasis e.toBasis).symm_apply_apply B
  have hC : C.conjTranspose * C = A := by
    dsimp [C]
    rw [← LinearMap.toMatrix_adjoint e b T,
      ← LinearMap.toMatrix_comp e.toBasis b.toBasis e.toBasis T.adjoint T,
      hT, LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis F.adjoint F,
      LinearMap.toMatrix_adjoint e e F, hF]
    exact hB.symm
  have hr : Module.finrank 𝕜 F.range = A.rank := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self]
    exact (Matrix.rank_eq_finrank_range_toLin B e.toBasis e.toBasis).symm
  exact ⟨Module.finrank 𝕜 F.range, hr, C, hC⟩

omit [DecidableEq Q] in
/-- Every exact Gram factor has at least the rank-many rows. -/
theorem factor_row_bound {N : Type*} [Fintype N]
    (A : Matrix Q Q 𝕜) (C : Matrix N Q 𝕜) (h : C.conjTranspose * C = A) :
    A.rank ≤ Fintype.card N := by
  rw [← h, Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height C

end

end WignerDilation.Support.MinimumGramFactor
