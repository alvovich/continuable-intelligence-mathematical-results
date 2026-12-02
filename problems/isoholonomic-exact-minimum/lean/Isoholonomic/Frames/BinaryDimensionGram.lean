import Isoholonomic.Frames.BlockOperatorNorm
import Isoholonomic.Frames.FrequencyCrossBounds
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The binary Gram matrix and the exact external-dimension obstruction -/

namespace Isoholonomic.Frames.BinaryDimensionGram

open Matrix MatrixTracePairing MatrixRankShortage FrequencyGramBounds
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
variable [Finite Q] in
/-- A block diagonal of positive matrices is positive, including empty blocks. -/
theorem positive_block_diagonal {R : Type*} [Finite R] (A : Matrix Q Q ℂ)
    (B : Matrix R R ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite R
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hB.isHermitian)
  intro x
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rw [← Sum.elim_comp_inl_inr (star x), sumElim_dotProduct_sumElim]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x ∘ Sum.inl))
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (x ∘ Sum.inr))

/-- The complementary binary target Gram. -/
def target (P : Matrix Q Q ℂ) : Matrix (Q ⊕ Q) (Q ⊕ Q) ℂ :=
  Matrix.fromBlocks (1 - P) 0 0 P

omit [Fintype Q] in
/-- The target is Hermitian whenever the prescribed connection is. -/
theorem target_hermitian (P : Matrix Q Q ℂ) (hP : P.IsHermitian) :
    (target P).IsHermitian :=
  (Matrix.isHermitian_one.sub hP).fromBlocks (by simp) hP

omit [Fintype Q] in
variable [Finite Q] in
/-- The target retains both positive contraction inequalities. -/
theorem target_positive (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) : (target P).PosSemidef :=
  positive_block_diagonal (1 - P) P hI hP

/-- Positivity and the complementary inequality imply the genuine operator-norm bound. -/
theorem contraction_norm (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) : ‖P‖ ≤ 1 := by
  apply PositiveMatrixGeometry.norm_le_of_order_bounds P hP.isHermitian 1 zero_le_one
  · simpa only [neg_smul, one_smul] using
      (neg_nonpos.mpr (show (0 : Matrix Q Q ℂ) ≤ 1 from zero_le_one)).trans hP.nonneg
  · simpa only [one_smul] using sub_nonneg.mp hI.nonneg

/-- All binary target eigenvalues lie in the unit interval, also beyond its dimension. -/
theorem excluded_bounds (P : Matrix Q Q ℂ) (hP : P.PosSemidef)
    (hI : (1 - P).PosSemidef) (k : ℕ) :
    0 ≤ excludedEigenvalue (target P) (target_hermitian P hP.isHermitian) k ∧
      excludedEigenvalue (target P) (target_hermitian P hP.isHermitian) k ≤ 1 := by
  have hnorm : ‖target P‖ ≤ 1 := by
    have hI' : (1 - (1 - P)).PosSemidef := by simpa only [sub_sub_cancel] using hP
    have h := BlockOperatorNorm.fromBlocks_norm_le (1 - P) (0 : Matrix Q Q ℂ) 0 P
      1 0 zero_le_one le_rfl (contraction_norm _ hI hI') (contraction_norm _ hP hI)
      (by simp) (by simp)
    simpa only [target, add_zero] using h
  unfold excludedEigenvalue
  split_ifs with hk
  · let e : Fin (Fintype.card (Q ⊕ Q)) ≃ Q ⊕ Q :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    let j := e ⟨k, hk⟩
    let _ : Nonempty (Q ⊕ Q) := ⟨j⟩
    have hj : (target_hermitian P hP.isHermitian).eigenvalues j =
        (target_hermitian P hP.isHermitian).eigenvalues₀ ⟨k, hk⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
    have hlo := (target_positive P hP hI).eigenvalues_nonneg j
    have hhi := spectrum.norm_le_norm_of_mem
      ((target_hermitian P hP.isHermitian).eigenvalues_mem_spectrum_real j)
    rw [hj] at hhi
    have hhi' : |(target_hermitian P hP.isHermitian).eigenvalues₀ ⟨k, hk⟩| ≤
        ‖target P‖ := by simpa only [Real.norm_eq_abs] using hhi
    exact ⟨by simpa only [hj] using hlo,
      (le_abs_self _).trans (hhi'.trans hnorm)⟩
  · exact ⟨le_rfl, zero_le_one⟩

variable {N : Type*} [Fintype N]

/-- The actual first two Fourier coefficients form a Gram of rank at most the external dimension. -/
def binaryGram (C : ℤ → Matrix N Q ℂ) : Matrix (Q ⊕ Q) (Q ⊕ Q) ℂ :=
  (Matrix.fromCols (C 0) (C 1)).conjTranspose * Matrix.fromCols (C 0) (C 1)

omit [DecidableEq Q] in
/-- The rank estimate uses the actual shared row space of both binary coefficients. -/
theorem binaryGram_rank (C : ℤ → Matrix N Q ℂ) : (binaryGram C).rank ≤ Fintype.card N := by
  rw [binaryGram, Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height _

/-- The target-minus-Gram norm is controlled by the diagonal and neighboring-frequency bounds. -/
theorem binaryGram_error (C : ℤ → Matrix N Q ℂ) (P : Matrix Q Q ℂ) {eta : ℝ}
    (h0 : HasSum (fun n => (C n).conjTranspose * C n) 1)
    (h1 : HasSum (fun n : ℤ => (n : ℝ) • ((C n).conjTranspose * C n)) P)
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n)) eta)
    (hx : HasSum (fun n => (C n).conjTranspose * C (n + 1)) 0) :
    ‖target P - binaryGram C‖ ≤ Real.sqrt (2 * eta) + 3 * eta / 2 := by
  have he0 : 0 ≤ eta := HasSum.nonneg (fun n =>
    mul_nonneg (by exact_mod_cast LatticeCost.cost_nonneg n)
      (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (C n)).trace_nonneg).1) hc
  obtain ⟨hA, hD⟩ := diagonal_errors C P h0 h1 hc
  have hcross := FrequencyCrossBounds.binary_cross_bound C h0 hc hx
  have hid : binaryGram C - target P = Matrix.fromBlocks
      ((C 0).conjTranspose * C 0 - (1 - P)) ((C 0).conjTranspose * C 1)
      (((C 0).conjTranspose * C 1).conjTranspose) ((C 1).conjTranspose * C 1 - P) := by
    rw [binaryGram, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols]
    ext i j
    cases i <;> cases j <;> simp [target, Matrix.conjTranspose_mul]
  rw [norm_sub_rev, hid]
  have hb := BlockOperatorNorm.hermitianBlocks_norm_le
    ((C 0).conjTranspose * C 0 - (1 - P)) ((C 1).conjTranspose * C 1 - P)
    ((C 0).conjTranspose * C 1) eta (Real.sqrt (2 * eta) + eta / 2) he0
    (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hA hD hcross
  linarith

/-- A positive excluded eigenvalue forces a quantitative Fourier-tail excess. -/
theorem excluded_le_excess (C : ℤ → Matrix N Q ℂ) (P : Matrix Q Q ℂ)
    (hP : P.IsHermitian) {eta : ℝ}
    (h0 : HasSum (fun n => (C n).conjTranspose * C n) 1)
    (h1 : HasSum (fun n : ℤ => (n : ℝ) • ((C n).conjTranspose * C n)) P)
    (hc : HasSum (fun n => (LatticeCost.cost n : ℝ) * tr ((C n).conjTranspose * C n)) eta)
    (hx : HasSum (fun n => (C n).conjTranspose * C (n + 1)) 0) :
    excludedEigenvalue (target P) (target_hermitian P hP) (Fintype.card N) ≤
      Real.sqrt (2 * eta) + 3 * eta / 2 :=
  (excludedEigenvalue_le_norm_error _ _ _ _ (binaryGram_rank C)).trans
    (binaryGram_error C P h0 h1 hc hx)

end

end Isoholonomic.Frames.BinaryDimensionGram
