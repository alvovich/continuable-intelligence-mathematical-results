import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Finite Fourier identities and an attaining four-mode frame -/

namespace IsoholonomicVerification.FourMode

open Matrix
open scoped ComplexConjugate

/-- Conditions at frequency zero and the positive shifts in the window `{-1, 0, 1, 2}`.
The weighted conditions come from the pointwise constant connection. -/
structure Conditions (A B C D : Matrix (Fin 3) (Fin 2) ℂ) : Prop where
  gram : Aᴴ * A + Bᴴ * B + Cᴴ * C + Dᴴ * D = 1
  moment : -(Aᴴ * A) + Cᴴ * C + (2 : ℤ) • (Dᴴ * D) = (1 / 2 : ℂ) • 1
  shiftOne : Aᴴ * B + Bᴴ * C + Cᴴ * D = 0
  shiftTwo : Aᴴ * C + Bᴴ * D = 0
  shiftThree : Aᴴ * D = 0
  weightedShiftOne : Bᴴ * C + (2 : ℤ) • (Cᴴ * D) = 0
  weightedShiftTwo : Aᴴ * C + (2 : ℤ) • (Bᴴ * D) = 0

/-- Combining the normalization and connection harmonics gives individual cross identities. -/
theorem cross_identities {A B C D : Matrix (Fin 3) (Fin 2) ℂ}
    (h : Conditions A B C D) :
    Aᴴ * C = 0 ∧ Bᴴ * D = 0 ∧ Aᴴ * D = 0 ∧
      Aᴴ * B = Cᴴ * D ∧ Bᴴ * C = -(2 : ℤ) • (Cᴴ * D) := by
  have hBD : Bᴴ * D = 0 := calc
    Bᴴ * D = (Aᴴ * C + (2 : ℤ) • (Bᴴ * D)) - (Aᴴ * C + Bᴴ * D) := by abel
    _ = 0 := by rw [h.weightedShiftTwo, h.shiftTwo, sub_zero]
  have hAC : Aᴴ * C = 0 := by simpa [hBD] using h.shiftTwo
  have hBC : Bᴴ * C = -(2 : ℤ) • (Cᴴ * D) := by
    simpa [neg_zsmul] using eq_neg_of_add_eq_zero_left h.weightedShiftOne
  have hAB : Aᴴ * B = Cᴴ * D := calc
    Aᴴ * B = (Aᴴ * B + Bᴴ * C + Cᴴ * D) -
        (Bᴴ * C + (2 : ℤ) • (Cᴴ * D)) + Cᴴ * D := by abel
    _ = Cᴴ * D := by rw [h.shiftOne, h.weightedShiftOne, sub_zero, zero_add]
  exact ⟨hAC, hBD, h.shiftThree, hAB, hBC⟩

noncomputable section

private def s : ℂ := (Real.sqrt 6 : ℝ)
private lemma conj_s : conj s = s := by simp [s]
private lemma s_sq : s ^ 2 = 6 := by
  rw [pow_two]
  unfold s
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

def A : Matrix (Fin 3) (Fin 2) ℂ := !![1/4, 0; 0, 0; 0, 0]
def B : Matrix (Fin 3) (Fin 2) ℂ := !![0, 3/4; 0, 0; s/4, 0]
def C : Matrix (Fin 3) (Fin 2) ℂ := !![0, 0; 3/4, 0; 0, -s/4]
def D : Matrix (Fin 3) (Fin 2) ℂ := !![0, 0; 0, 1/4; 0, 0]

/-- The explicit Fourier coefficients satisfy the frame and connection equations. -/
theorem witness_conditions : Conditions A B C D := by
  constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
        two_zsmul, Matrix.add_apply, Matrix.smul_apply, Matrix.ofNat_apply,
        Complex.conj_ofNat, conj_s] <;>
      ring_nf <;> norm_num [s_sq]

/-- The dimensionless excess of the explicit attaining frame. -/
theorem witness_excess : (2 : ℂ) * (Aᴴ * A + Dᴴ * D).trace = 1/4 := by
  norm_num [A, D, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_two, Complex.conj_ofNat]

/-- The Fourier polynomials obey the frame and connection equations on the unit circle. -/
theorem witness_pointwise (z w : ℂ) (hz : conj z = w) (hw : conj w = z) (hzw : w * z = 1) :
    let Y := w • A + B + z • C + z^2 • D
    let J := -w • A + z • C + (2 * z^2) • D
    Yᴴ * Y = 1 ∧ Yᴴ * J = (1 / 2 : ℂ) • 1 := by
  dsimp only
  constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
        hz, hw, conj_s, Complex.conj_ofNat] <;> ring_nf
  · linear_combination (5/8 : ℂ) * hzw + (1/16 : ℂ) * s_sq
  · linear_combination (3*z/16) * hzw - (z/16) * s_sq
  · linear_combination (3*w/16) * hzw - (w/16) * s_sq
  · linear_combination ((w*z+7)/16) * hzw + (w*z/16) * s_sq
  · linear_combination (1/2 : ℂ) * hzw
  · linear_combination (3*z/8) * hzw - (z/16) * s_sq
  · linear_combination (3*w/16) * hzw
  · linear_combination ((2*w*z+8)/16) * hzw + (w*z/16) * s_sq

end

end IsoholonomicVerification.FourMode
