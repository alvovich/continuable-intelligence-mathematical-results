import WignerDilation.Bounds
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive effects from a square-sum bound
-/

namespace WignerDilation

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def cubeSize (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  Fintype.card (Signs ι)

private theorem cubeSize_pos : 0 < cubeSize ι := by
  unfold cubeSize
  positivity

private theorem sum_signedSum (Y : ι → Matrix n n ℂ) :
    ∑ ε : Signs ι, signedSum Y ε = 0 := by
  simp only [signedSum]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, sum_sign]

private theorem sum_sign_smul_signedSum (Y : ι → Matrix n n ℂ) (i : ι) :
    ∑ ε : Signs ι, sign ε i • signedSum Y ε = cubeSize ι • Y i := by
  simp only [signedSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_sign_pair, ite_smul, zero_smul]
  simp [cubeSize]

variable [Fintype n]

omit [DecidableEq ι] in
private theorem signedSum_square (Y : ι → Matrix n n ℂ) (ε : Signs ι) :
    signedSum Y ε * signedSum Y ε =
      ∑ i, ∑ j, (sign ε i * sign ε j) • (Y i * Y j) := by
  simp only [signedSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (sign ε j)]

private theorem sum_signedSum_square (Y : ι → Matrix n n ℂ) :
    (∑ ε : Signs ι, signedSum Y ε * signedSum Y ε) = cubeSize ι • ∑ i, Y i * Y i := by
  simp only [signedSum_square, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_sign_pair, ite_smul, zero_smul]
  simp [cubeSize]

private theorem sum_sign_smul_signedSum_square (Y : ι → Matrix n n ℂ) (i : ι) :
    ∑ ε : Signs ι, sign ε i • (signedSum Y ε * signedSum Y ε) = 0 := by
  simp only [signedSum_square, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_assoc, sum_sign_triple, zero_smul]
  simp

variable [DecidableEq n]

private noncomputable def residual (Y : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  1 - ∑ i, Y i * Y i

private noncomputable def rawEffect (Y : ι → Matrix n n ℂ) (ε : Signs ι) : Matrix n n ℂ :=
  (1 + signedSum Y ε) * (1 + signedSum Y ε) + residual Y

/-- The sign-indexed effects of the square-sum certificate. -/
noncomputable def squareSumEffects (Y : ι → Matrix n n ℂ) (ε : Signs ι) : Matrix n n ℂ :=
  (2 * cubeSize ι)⁻¹ • rawEffect Y ε

omit [DecidableEq ι] in
private theorem rawEffect_expand (Y : ι → Matrix n n ℂ) (ε : Signs ι) :
    rawEffect Y ε =
      1 + signedSum Y ε + signedSum Y ε + signedSum Y ε * signedSum Y ε + residual Y := by
  unfold rawEffect
  noncomm_ring

omit [Fintype n] [DecidableEq n] in
private theorem sum_const_cube (A : Matrix n n ℂ) : (∑ _ : Signs ι, A) = cubeSize ι • A := by
  rw [Finset.sum_const, Finset.card_univ, cubeSize, Nat.cast_smul_eq_nsmul]

private theorem sum_rawEffect (Y : ι → Matrix n n ℂ) :
    ∑ ε : Signs ι, rawEffect Y ε = (2 * cubeSize ι) • (1 : Matrix n n ℂ) := by
  simp only [rawEffect_expand, Finset.sum_add_distrib, sum_const_cube, sum_signedSum,
    add_zero, sum_signedSum_square, residual, smul_sub]
  rw [two_mul (cubeSize ι), add_smul]
  abel

private theorem sum_sign_smul_rawEffect (Y : ι → Matrix n n ℂ) (i : ι) :
    ∑ ε : Signs ι, sign ε i • rawEffect Y ε = (2 * cubeSize ι) • Y i := by
  simp only [rawEffect_expand, smul_add, Finset.sum_add_distrib, sum_sign_smul_signedSum,
    sum_sign_smul_signedSum_square, ← Finset.sum_smul, sum_sign, zero_smul, zero_add, add_zero]
  rw [two_mul (cubeSize ι), add_smul]

/-- A Hermitian tuple with square sum at most the identity has joint sign effects. -/
theorem squareSumEffects_joint {Y : ι → Matrix n n ℂ}
    (hY : ∀ i, (Y i).IsHermitian) (hR : (1 - ∑ i, Y i * Y i).PosSemidef) :
    Joint Y (squareSumEffects Y) := by
  have hp : 0 < 2 * cubeSize ι := mul_pos (by norm_num) cubeSize_pos
  constructor
  · intro ε
    have hA : (1 + signedSum Y ε).IsHermitian :=
      Matrix.isHermitian_one.add (signedSum_hermitian hY ε)
    have hsq := Matrix.posSemidef_conjTranspose_mul_self (1 + signedSum Y ε)
    rw [hA.eq] at hsq
    exact (hsq.add hR).smul (inv_nonneg.mpr hp.le)
  · simp only [squareSumEffects, ← Finset.smul_sum, sum_rawEffect, smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul]
  · intro i
    unfold squareSumEffects
    simp_rw [smul_comm (sign _ i) ((2 * cubeSize ι)⁻¹)]
    rw [← Finset.smul_sum, sum_sign_smul_rawEffect, smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul]

/-- The norm bound gives a dilation scale directly for any nonzero square sum. -/
theorem upperScale_joint {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (hQ : ‖∑ i, X i * X i‖ ≠ 0) :
    let t := (Real.sqrt ‖∑ i, X i * X i‖)⁻¹
    Joint (fun i => t • X i) (squareSumEffects (fun i => t • X i)) := by
  let Q := ∑ i, X i * X i
  let q := ‖Q‖
  let t := (Real.sqrt q)⁻¹
  change Joint (fun i => t • X i) (squareSumEffects (fun i => t • X i))
  have hp : 0 < q := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ)
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hQpos : Q.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    simpa only [(hX i).eq] using Matrix.posSemidef_conjTranspose_mul_self (X i)
  have hle : Q ≤ q • (1 : Matrix n n ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isHermitian_iff_isSelfAdjoint.mp hQpos.isHermitian).le_algebraMap_norm_self
  have hqt : (t * t) * q = 1 := by
    dsimp [t]
    field_simp [hs]
    nlinarith [Real.sq_sqrt hp.le]
  apply squareSumEffects_joint (fun i => (hX i).smul (IsSelfAdjoint.all t))
  apply Matrix.le_iff.mp
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.smul_sum]
  have h := smul_le_smul_of_nonneg_left hle (show 0 ≤ t * t by positivity)
  simpa only [smul_smul, hqt, one_smul] using h

end WignerDilation
