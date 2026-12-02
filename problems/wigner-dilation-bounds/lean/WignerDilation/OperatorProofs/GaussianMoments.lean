import WignerDilation.OperatorProofs.GaussianSquare
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory

private noncomputable def rowGaussianMgf (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

private theorem rowGaussianMgf_smooth : ContDiff ℝ ⊤ rowGaussianMgf := by
  unfold rowGaussianMgf
  fun_prop

private theorem rowGaussianMgf_deriv :
    deriv rowGaussianMgf = fun t ↦ t * rowGaussianMgf t := by
  funext t
  change deriv (fun t ↦ Real.exp (t ^ 2 / 2)) t = t * Real.exp (t ^ 2 / 2)
  rw [_root_.deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, deriv_id'', mul_one]
  ring

private theorem rowGaussianMgf_differentiable_iterated (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n rowGaussianMgf) :=
  rowGaussianMgf_smooth.differentiable_iteratedDeriv n (by simp)

private theorem iteratedDeriv_id_mul_rowGaussianMgf (n : ℕ) :
    iteratedDeriv (n + 1) (fun t ↦ t * rowGaussianMgf t) =
      fun t ↦ t * iteratedDeriv (n + 1) rowGaussianMgf t +
        (n + 1 : ℕ) * iteratedDeriv n rowGaussianMgf t := by
  induction n with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_one]
    funext t
    rw [deriv_fun_mul (by fun_prop) (rowGaussianMgf_smooth.differentiable (by simp) t)]
    simp
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h₀ := rowGaussianMgf_differentiable_iterated n t
    have h₁ := rowGaussianMgf_differentiable_iterated (n + 1) t
    have hleft : DifferentiableAt ℝ (fun x : ℝ ↦ x * iteratedDeriv (n + 1) rowGaussianMgf x) t := by
      fun_prop
    have hright : DifferentiableAt ℝ
        (fun x : ℝ ↦ (n + 1 : ℕ) * iteratedDeriv n rowGaussianMgf x) t := by
      fun_prop
    rw [deriv_fun_add hleft hright]
    rw [deriv_fun_mul (by fun_prop) h₁, deriv_const_mul _ h₀,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    simp only [Nat.cast_add, Nat.cast_one, deriv_id'', one_mul]
    ring

private theorem rowGaussian_mgf_id :
    mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = rowGaussianMgf := by
  unfold rowGaussianMgf
  simpa only [zero_mul, zero_add, NNReal.coe_one, one_mul] using
    mgf_fun_id_gaussianReal (μ := 0) (v := 1)

theorem integral_pow_standardGaussian_succ_succ (n : ℕ) :
    ∫ x, x ^ (n + 2) ∂gaussianReal 0 1 =
      ((n + 1 : ℕ) : ℝ) * ∫ x, x ^ n ∂gaussianReal 0 1 := by
  change ∫ x, ((fun y : ℝ ↦ y) ^ (n + 2)) x ∂gaussianReal 0 1 =
    ((n + 1 : ℕ) : ℝ) * ∫ x, ((fun y : ℝ ↦ y) ^ n) x ∂gaussianReal 0 1
  rw [← iteratedDeriv_mgf_zero (by simp), ← iteratedDeriv_mgf_zero (by simp), rowGaussian_mgf_id]
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ',
    rowGaussianMgf_deriv, iteratedDeriv_id_mul_rowGaussianMgf]
  ring

open Nat in
theorem integral_even_pow_standardGaussian (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂gaussianReal 0 1 = (2 * n - 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using integral_sq_standardGaussian
    | succ n =>
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by omega,
        integral_pow_standardGaussian_succ_succ, ih]
      rw [show 2 * (n + 1) + 2 - 1 = (2 * (n + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, Nat.cast_mul]
      congr 1

theorem integral_odd_pow_standardGaussian (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂gaussianReal 0 1 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      integral_pow_standardGaussian_succ_succ, ih, mul_zero]

end WignerDilation.OperatorProofs
