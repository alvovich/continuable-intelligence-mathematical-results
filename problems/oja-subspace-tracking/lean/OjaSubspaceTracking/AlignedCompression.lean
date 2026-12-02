import Mathlib.Analysis.CStarAlgebra.Matrix

namespace OjaSubspaceTracking

open Matrix
open scoped Matrix.Norms.L2Operator

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]

omit [DecidableEq n] in
theorem opNorm_le_one_of_stiefel (U : Matrix n r ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal] at h
  have hN : ‖(1 : r → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ by simp)
  have hSq : ‖U‖ ^ 2 ≤ 1 := by rw [sq, ← h]; exact hN
  nlinarith [norm_nonneg U]

/-- For principal frames the alignment error has the paper's sharp universal multiplier. -/
theorem principal_frames_difference_le
    (U Q : Matrix n r ℂ) (hU : Uᴴ * U = 1) (hQ : Qᴴ * Q = 1) (c : r → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hC : Qᴴ * U = diagonal (fun i ↦ (c i : ℂ))) :
    ‖U - Q‖ ≤ Real.sqrt 2 * ‖(1 - Q * Qᴴ) * (U * Uᴴ)‖ := by
  let D := (1 - Q * Qᴴ) * U
  have hE : Uᴴ * Q = diagonal (fun i ↦ (c i : ℂ)) := by
    have he := congrArg Matrix.conjTranspose hC
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose] at he
    rw [he]
    congr 1
    ext i
    simp
  have hB : (U - Q)ᴴ * (U - Q) = diagonal (fun i ↦ ((2 - 2 * c i : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      hU, hQ, hE, hC]
    simp only [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    ext i
    push_cast
    ring
  have hProj : (1 - Q * Qᴴ)ᴴ * (1 - Q * Qᴴ) = 1 - Q * Qᴴ := by
    have hId : (Q * Qᴴ) * (Q * Qᴴ) = Q * Qᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hId, sub_self, sub_zero]
  have hD : Dᴴ * D = diagonal (fun i ↦ ((1 - c i ^ 2 : ℝ) : ℂ)) := by
    change ((1 - Q * Qᴴ) * U)ᴴ * ((1 - Q * Qᴴ) * U) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 - Q * Qᴴ)ᴴ),
      hProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hU,
      Matrix.mul_assoc Q, ← Matrix.mul_assoc Uᴴ, hE, hC, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    ext i
    push_cast
    simp only [sq]
  have hD₁ : D = ((1 - Q * Qᴴ) * (U * Uᴴ)) * U := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc U, hU, Matrix.mul_one]
  have hDist : ‖D‖ ≤ ‖(1 - Q * Qᴴ) * (U * Uᴴ)‖ := by
    nth_rw 1 [hD₁]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (opNorm_le_one_of_stiefel U hU))
  have hGr : ‖diagonal (fun i ↦ ((2 - 2 * c i : ℝ) : ℂ))‖ ≤ 2 * ‖Dᴴ * D‖ := by
    rw [Matrix.l2_opNorm_diagonal, hD, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      _ ≤ 2 * ‖((1 - c i ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [(hc i).2]),
          abs_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left (hc i).2 (hc i).1])]
        nlinarith [mul_le_mul_of_nonneg_left (hc i).2 (hc i).1]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun j ↦ ((1 - c j ^ 2 : ℝ) : ℂ)) i) (by norm_num)
  refine (show ‖U - Q‖ ≤ Real.sqrt 2 * ‖D‖ by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq (‖U - Q‖), sq (‖D‖),
      ← Matrix.l2_opNorm_conjTranspose_mul_self (U - Q),
      ← Matrix.l2_opNorm_conjTranspose_mul_self D, hB]
    exact hGr).trans (mul_le_mul_of_nonneg_left hDist (Real.sqrt_nonneg _))

/-- Compressing onto principal-aligned frames gives the stated operator-norm error. -/
theorem aligned_compression_bound
    (A : Matrix n n ℂ) (U Q : Matrix n r ℂ) (hU : Uᴴ * U = 1) (hQ : Qᴴ * Q = 1)
    (c : r → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hC : Qᴴ * U = diagonal (fun i ↦ (c i : ℂ))) :
    ‖Uᴴ * A * U - Qᴴ * A * Q‖ ≤
      2 * Real.sqrt 2 * ‖A‖ * ‖(1 - Q * Qᴴ) * (U * Uᴴ)‖ := by
  have hE : Uᴴ * A * U - Qᴴ * A * Q = (U - Q)ᴴ * A * U + Qᴴ * A * (U - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h₁ : ‖(U - Q)ᴴ * A * U‖ ≤ ‖U - Q‖ * ‖A‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have h := mul_le_mul (Matrix.l2_opNorm_mul ((U - Q)ᴴ) A)
      (opNorm_le_one_of_stiefel U hU) (norm_nonneg _) (by positivity)
    simpa only [Matrix.l2_opNorm_conjTranspose, mul_one] using h
  have h₂ : ‖Qᴴ * A * (U - Q)‖ ≤ ‖A‖ * ‖U - Q‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (opNorm_le_one_of_stiefel Q hQ) (norm_nonneg A)
  rw [hE]
  calc
    _ ≤ ‖(U - Q)ᴴ * A * U‖ + ‖Qᴴ * A * (U - Q)‖ := norm_add_le _ _
    _ ≤ ‖U - Q‖ * ‖A‖ + ‖A‖ * ‖U - Q‖ := add_le_add h₁ h₂
    _ = (2 * ‖A‖) * ‖U - Q‖ := by ring
    _ ≤ (2 * ‖A‖) * (Real.sqrt 2 * ‖(1 - Q * Qᴴ) * (U * Uᴴ)‖) :=
      mul_le_mul_of_nonneg_left (principal_frames_difference_le U Q hU hQ c hc hC) (by positivity)
    _ = _ := by ring

end OjaSubspaceTracking
