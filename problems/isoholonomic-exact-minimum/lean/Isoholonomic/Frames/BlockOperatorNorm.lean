import Isoholonomic.Frames.MatrixRankShortage

/-! # Sharp symmetric two-block operator-norm bounds -/

namespace Isoholonomic.Frames.BlockOperatorNorm

open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {𝕜 Q R : Type*} [RCLike 𝕜] [Fintype Q] [Fintype R]
  [DecidableEq Q] [DecidableEq R]

omit [DecidableEq Q] [DecidableEq R] in
/-- The Euclidean sum decomposition preserves the actual squared norm. -/
theorem sum_norm_sq (x : EuclideanSpace 𝕜 (Q ⊕ R)) :
    ‖x‖ ^ 2 = ‖toLp 2 (x.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (x.ofLp ∘ Sum.inr)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]

/-- Equal diagonal and off-diagonal norm bounds give their sum, without a dimension factor. -/
theorem fromBlocks_norm_le (A : Matrix Q Q 𝕜) (B : Matrix Q R 𝕜)
    (C : Matrix R Q 𝕜) (D : Matrix R R 𝕜) (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hA : ‖A‖ ≤ d) (hD : ‖D‖ ≤ d) (hB : ‖B‖ ≤ r) (hC : ‖C‖ ≤ r) :
    ‖Matrix.fromBlocks A B C D‖ ≤ d + r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hd hr)
  intro z
  let x : EuclideanSpace 𝕜 Q := toLp 2 (z.ofLp ∘ Sum.inl)
  let y : EuclideanSpace 𝕜 R := toLp 2 (z.ofLp ∘ Sum.inr)
  let u : EuclideanSpace 𝕜 Q := toLp 2 (A *ᵥ x.ofLp + B *ᵥ y.ofLp)
  let v : EuclideanSpace 𝕜 R := toLp 2 (C *ᵥ x.ofLp + D *ᵥ y.ofLp)
  have hx : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := sum_norm_sq z
  have hu : ‖u‖ ≤ d * ‖x‖ + r * ‖y‖ := by
    dsimp [u]
    exact (norm_add_le _ _).trans (add_le_add
      ((A.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x)))
      ((B.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg y))))
  have hv : ‖v‖ ≤ r * ‖x‖ + d * ‖y‖ := by
    dsimp [v]
    exact (norm_add_le _ _).trans (add_le_add
      ((C.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg x)))
      ((D.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg y))))
  have he : ‖Matrix.toEuclideanLin (Matrix.fromBlocks A B C D) z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, u, v, x, y]
  have hu2 : ‖u‖ ^ 2 ≤ (d * ‖x‖ + r * ‖y‖) ^ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ (r * ‖x‖ + d * ‖y‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hxy : 0 ≤ d * r * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg hd hr) (sq_nonneg _)
  change ‖Matrix.toEuclideanLin (Matrix.fromBlocks A B C D) z‖ ≤ (d + r) * ‖z‖
  have hs : ‖Matrix.toEuclideanLin (Matrix.fromBlocks A B C D) z‖ ^ 2 ≤
      ((d + r) * ‖z‖) ^ 2 := by
    rw [he, mul_pow, hx]
    nlinarith
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.fromBlocks A B C D) z),
    mul_nonneg (add_nonneg hd hr) (norm_nonneg z)]

/-- Hermitian off-diagonal blocks need only one spectral norm estimate. -/
theorem hermitianBlocks_norm_le (A D C : Matrix Q Q 𝕜) (d r : ℝ)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hA : ‖A‖ ≤ d) (hD : ‖D‖ ≤ d) (hC : ‖C‖ ≤ r) :
    ‖Matrix.fromBlocks A C C.conjTranspose D‖ ≤ d + r :=
  fromBlocks_norm_le A C C.conjTranspose D d r hd hr hA hD hC
    (by simpa only [Matrix.l2_opNorm_conjTranspose] using hC)

end

end Isoholonomic.Frames.BlockOperatorNorm
