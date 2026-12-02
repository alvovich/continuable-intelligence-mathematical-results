import Isoholonomic.Frames.MinimumGramFactor
import Isoholonomic.Frames.ComplementaryRank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Trace evaluation of homogeneous horizontal speed in codimension one -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The rank-one complement of a codimension-one isometry has a one-row Gram factor. -/
theorem exists_complement_factor (hcard : Fintype.card ι = Fintype.card κ + 1)
    (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) :
    ∃ C : Matrix (Fin 1) ι ℂ, Cᴴ * C = 1 - A * Aᴴ := by
  let P := A * Aᴴ
  let Q := 1 - P
  have hPP : P * P = P := by
    dsimp [P]
    calc
      A * Aᴴ * (A * Aᴴ) = A * (Aᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hA, Matrix.mul_one]
  have hQQ : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPP]; abel
  have hQH : Qᴴ = Q := by simp [Q, P, Matrix.conjTranspose_mul]
  have hQ : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQH, hQQ] at h
  have hPr : P.rank = Fintype.card κ := by
    rw [show P = A * Aᴴ from rfl, Matrix.rank_self_mul_conjTranspose,
      ← Matrix.rank_conjTranspose_mul_self A, hA, Matrix.rank_one]
  have hQr : Q.rank = 1 := by
    have hr := ComplementaryRank.matrix_rank_identity P
    rw [hPP, sub_self, Matrix.rank_zero, add_zero, hPr, hcard] at hr
    exact Nat.add_left_cancel hr
  obtain ⟨r, hr, C, hC⟩ := MinimumGramFactor.exists_minimum_factor Q hQ
  rw [hQr] at hr
  subst r
  exact ⟨C, hC⟩

omit [DecidableEq ι] [DecidableEq κ] in
private theorem trace_compression (A : Matrix ι κ ℂ) (D : Matrix ι ι ℂ) :
    (Aᴴ * (D * A)).trace = (D * (A * Aᴴ)).trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem trace_compression_mul_self (A : Matrix ι κ ℂ) (D : Matrix ι ι ℂ) :
    ((Aᴴ * (D * A)) * (Aᴴ * (D * A))).trace = (D * (A * Aᴴ) * D * (A * Aᴴ)).trace := by
  calc
    _ = (Aᴴ * ((D * A) * (Aᴴ * (D * A)))).trace := by rw [Matrix.mul_assoc Aᴴ]
    _ = (((D * A) * (Aᴴ * (D * A))) * Aᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem trace_one_dimensional_mul_self (Z : Matrix (Fin 1) (Fin 1) ℂ) :
    (Z * Z).trace = Z.trace ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

omit [DecidableEq ι] in
/-- The trace of the squared generator minus the squared diagonal-block traces is twice the
off-diagonal energy. The one-row Gram factor supplies the scalar complementary block. -/
theorem codimension_one_trace_identity (hcard : Fintype.card ι = Fintype.card κ + 1)
    (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) (D : Matrix ι ι ℂ) :
    let Y := Aᴴ * (D * A)
    2 * ((Aᴴ * ((D * D) * A)).trace - (Y * Y).trace) =
      (D * D).trace - (Y * Y).trace - (D.trace - Y.trace) ^ 2 := by
  classical
  intro Y
  obtain ⟨C, hC⟩ := exists_complement_factor hcard A hA
  let P := A * Aᴴ
  let Q := 1 - P
  let Z := C * (D * Cᴴ)
  have hpq : P + Q = 1 := by dsimp [Q]; abel
  have hY : Y.trace = (D * P).trace := trace_compression A D
  have hYY : (Y * Y).trace = (D * P * D * P).trace := trace_compression_mul_self A D
  have hZ : Z.trace = (D * Q).trace := by
    simpa only [Z, Matrix.conjTranspose_conjTranspose, hC] using trace_compression Cᴴ D
  have hZZ : (Z * Z).trace = (D * Q * D * Q).trace := by
    simpa only [Z, Matrix.conjTranspose_conjTranspose, hC] using
      trace_compression_mul_self Cᴴ D
  have hsplit : D.trace = Y.trace + Z.trace := by
    rw [hY, hZ, ← Matrix.trace_add, ← mul_add, hpq, mul_one]
  have hsplit₂ : (D * D).trace = (D * D * P).trace + (D * D * Q).trace := by
    rw [← Matrix.trace_add, ← mul_add, hpq, mul_one]
  have hsplitP : (D * D * P).trace = (D * P * D * P).trace + (D * Q * D * P).trace := by
    rw [← Matrix.trace_add, ← add_mul, ← add_mul, ← mul_add, hpq, mul_one]
  have hsplitQ : (D * D * Q).trace = (D * P * D * Q).trace + (D * Q * D * Q).trace := by
    rw [← Matrix.trace_add, ← add_mul, ← add_mul, ← mul_add, hpq, mul_one]
  have hcross : (D * P * D * Q).trace = (D * Q * D * P).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (D * P) (D * Q)
  have hz : D.trace - Y.trace = Z.trace := by rw [hsplit]; abel
  rw [trace_compression, hz, ← trace_one_dimensional_mul_self Z, hZZ, hYY, hsplit₂,
    hsplitP, hsplitQ, hcross]
  ring

omit [DecidableEq κ] [Fintype κ] in
private theorem compressed_diagonal_entry_re (A : Matrix ι κ ℂ) (x : ι → ℝ) (j : κ) :
    ((Aᴴ * (diagonal (fun r => (x r : ℂ)) * A)) j j).re =
      ∑ r, x r * Complex.normSq (A r j) := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  change (star (A r j) * ((x r : ℂ) * A r j)).re = _
  rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq ι] [Fintype κ] in
private theorem normSq_column_sum (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) (j : κ) :
    ∑ r, Complex.normSq (A r j) = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hA j) j)
  simpa only [Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re]
      using h

/-- The squared speed of a homogeneous horizontal frame with one normal direction is determined
by the two spectra. The phase-closing condition is irrelevant to this finite trace identity. -/
theorem codimension_one_speed (hcard : Fintype.card ι = Fintype.card κ + 1)
    (A : Matrix ι κ ℂ) (x : ι → ℝ) (y : κ → ℝ) (hA : Aᴴ * A = 1)
    (hH : Aᴴ * (diagonal (fun r => (x r : ℂ)) * A) = diagonal fun j => (y j : ℂ)) :
    ∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j) =
      (∑ r, x r ^ 2 - ∑ j, y j ^ 2 - (∑ r, x r - ∑ j, y j) ^ 2) / 2 := by
  let D := diagonal (fun r => (x r : ℂ))
  let Y := diagonal (fun j => (y j : ℂ))
  have hD₂ : D * D = diagonal fun r => ((x r ^ 2 : ℝ) : ℂ) := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    simp only [pow_two, Complex.ofReal_mul]
  have hY₂ : Y * Y = diagonal fun j => ((y j ^ 2 : ℝ) : ℂ) := by
    dsimp [Y]
    rw [Matrix.diagonal_mul_diagonal]
    simp only [pow_two, Complex.ofReal_mul]
  have hcol : ∀ j, ∑ r, x r * Complex.normSq (A r j) = y j := fun j => by
    rw [← compressed_diagonal_entry_re, hH, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hspeed : (∑ j, ∑ r, (x r - y j) ^ 2 * Complex.normSq (A r j)) =
      (Aᴴ * ((D * D) * A)).trace.re - ∑ j, y j ^ 2 := by
    rw [hD₂, Matrix.trace, Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.diag_apply, compressed_diagonal_entry_re]
    calc
      _ = ∑ r, (x r ^ 2 * Complex.normSq (A r j) -
          (2 * y j) * (x r * Complex.normSq (A r j)) + y j ^ 2 * Complex.normSq (A r j)) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hcol, normSq_column_sum A hA]
        ring
  have hid := codimension_one_trace_identity hcard A hA D
  dsimp only at hid
  rw [hH, hD₂, hY₂] at hid
  rw [hspeed]
  have hre := congrArg Complex.re hid
  simp only [D, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  rw [← hD₂] at hre
  linarith

#print axioms exists_complement_factor
#print axioms codimension_one_speed

end

end Isoholonomic.Frames.IsoholonomicHomogeneous
