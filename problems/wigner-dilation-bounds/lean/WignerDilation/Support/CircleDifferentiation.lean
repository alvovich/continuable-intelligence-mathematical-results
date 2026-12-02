import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # Fourier coefficients of the derivative of a periodic function -/

namespace WignerDilation.Support.CircleDifferentiation

open scoped ComplexConjugate
open MeasureTheory Set AddCircle

/-- Differentiation of an actual periodic function multiplies its Fourier coefficients
by the integer frequency, including the zero-frequency case. Only an integrable derivative
and endpoint agreement are needed. -/
theorem coefficient_derivative {f f' : ℝ → ℂ}
    (h : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hi : IntervalIntegrable f' volume 0 1) (hp : f 1 = f 0) (n : ℤ) :
    fourierCoeffOn zero_lt_one f' n =
      (2 * Real.pi * Complex.I * n) * fourierCoeffOn zero_lt_one f n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, div_one,
      one_smul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi, hp, sub_self]
  · have he := fourierCoeffOn_of_hasDerivAt zero_lt_one hn h hi
    simp only [hp, sub_self, mul_zero, sub_zero, Complex.ofReal_one,
      Complex.ofReal_zero, zero_sub, one_mul] at he
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hc : (-2 * (Real.pi : ℂ) * Complex.I * n) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn'
    have he' := congrArg (fun z : ℂ => (-2 * Real.pi * Complex.I * n) * z) he
    field_simp at he'
    exact (neg_inj.mp he').symm

end WignerDilation.Support.CircleDifferentiation
