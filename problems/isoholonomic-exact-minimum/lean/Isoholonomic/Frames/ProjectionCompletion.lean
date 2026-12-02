import Isoholonomic.Frames.MinimumGramFactor
import Isoholonomic.Frames.ComplementaryRank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Orthogonal two-mode factors and their exact minimum external dimension -/

namespace Isoholonomic.Frames.ProjectionCompletion

open scoped MatrixOrder ComplexOrder
open Matrix

noncomputable section

variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]

/-- Every pair of orthogonal factors of P and its complement needs the defect-rank dimension. -/
theorem orthogonal_pair_dimension_bound {N : Type*} [Fintype N]
    (P : Matrix Q Q 𝕜) (A B : Matrix N Q 𝕜)
    (hA : A.conjTranspose * A = 1 - P) (hB : B.conjTranspose * B = P)
    (hAB : A.conjTranspose * B = 0) :
    Fintype.card Q + (P - P * P).rank ≤ Fintype.card N := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAB
  rw [Matrix.rank_conjTranspose] at h
  have hAr : A.rank = (1 - P).rank := by rw [← hA, Matrix.rank_conjTranspose_mul_self]
  have hBr : B.rank = P.rank := by rw [← hB, Matrix.rank_conjTranspose_mul_self]
  rw [hAr, hBr, add_comm, ComplementaryRank.matrix_rank_identity P] at h
  exact h

/-- Positive contraction data have orthogonal factors in exactly the required external dimension.
The zero and projection cases are included in the same construction. -/
theorem exists_optimal_pair (P : Matrix Q Q 𝕜) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) :
    ∃ r s : ℕ, r + s = Fintype.card Q + (P - P * P).rank ∧
      ∃ A B : Matrix (Fin r ⊕ Fin s) Q 𝕜,
        A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
        A.conjTranspose * B = 0 := by
  obtain ⟨r, hr, A₀, hA₀⟩ := MinimumGramFactor.exists_minimum_factor (1 - P) hI
  obtain ⟨s, hs, B₀, hB₀⟩ := MinimumGramFactor.exists_minimum_factor P hP
  let A : Matrix (Fin r ⊕ Fin s) Q 𝕜 := Matrix.fromRows A₀ 0
  let B : Matrix (Fin r ⊕ Fin s) Q 𝕜 := Matrix.fromRows 0 B₀
  refine ⟨r, s, ?_, A, B, ?_, ?_, ?_⟩
  · rw [hr, hs, add_comm, ComplementaryRank.matrix_rank_identity]
  · simpa [A, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows] using hA₀
  · simpa [B, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows] using hB₀
  · simp [A, B, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]

/-- The same optimal pair in standard finite coordinates. -/
theorem exists_optimal_pair_fin (P : Matrix Q Q 𝕜) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) :
    ∃ A B : Matrix (Fin (Fintype.card Q + (P - P * P).rank)) Q 𝕜,
      A.conjTranspose * A = 1 - P ∧ B.conjTranspose * B = P ∧
      A.conjTranspose * B = 0 := by
  obtain ⟨r, s, hd, A, B, hA, hB, hAB⟩ := exists_optimal_pair P hP hI
  let e : Fin (Fintype.card Q + (P - P * P).rank) ≃ Fin r ⊕ Fin s :=
    (finCongr hd.symm).trans finSumFinEquiv.symm
  refine ⟨A.submatrix e id, B.submatrix e id, ?_, ?_, ?_⟩
  all_goals rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  · exact hA
  · exact hB
  · exact hAB

end

end Isoholonomic.Frames.ProjectionCompletion
