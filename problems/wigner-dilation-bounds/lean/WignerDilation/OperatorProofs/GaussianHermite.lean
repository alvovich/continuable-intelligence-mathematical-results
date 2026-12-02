import WignerDilation.OperatorProofs.GaussianMonomial
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # The Gaussian expectation and recurrence of the Hermite basis -/

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory Polynomial
open scoped Polynomial ENNReal

private theorem integral_gaussian_pow_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have hp : MemLp (fun x : ℝ => x) (n : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  refine hp.integrable_norm_pow'.mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun x => by rw [norm_pow]

private theorem integral_gaussian_polynomial_integrable (P : ℝ[X]) :
    Integrable P.eval (gaussianReal 0 1) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
    have heq : (A + B).eval = A.eval + B.eval := funext fun _ => eval_add
    rw [heq]
    exact hA.add hB
  | monomial n a =>
    simpa only [eval_monomial] using (integral_gaussian_pow_integrable n).const_mul a

private theorem integral_gaussian_mul_polynomial_integrable (P : ℝ[X]) :
    Integrable (fun x => x * P.eval x) (gaussianReal 0 1) := by
  have h : (X * P).eval = fun x => x * P.eval x := funext fun _ => by rw [eval_mul, eval_X]
  rw [← h]
  exact integral_gaussian_polynomial_integrable (X * P)

/-- The ordinary Gaussian integration-by-parts identity on actual real polynomials. -/
theorem integral_gaussian_poly_stein (P : ℝ[X]) :
    ∫ x, x * P.eval x ∂gaussianReal 0 1 = ∫ x, P.derivative.eval x ∂gaussianReal 0 1 := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
    have intA := integral_gaussian_mul_polynomial_integrable A
    have intB := integral_gaussian_mul_polynomial_integrable B
    simp only [eval_add, mul_add, derivative_add]
    rw [integral_add intA intB, integral_add (integral_gaussian_polynomial_integrable A.derivative)
      (integral_gaussian_polynomial_integrable B.derivative), hA, hB]
  | monomial n a =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, eval_C, derivative_C, eval_zero, integral_zero]
      rw [integral_mul_const]
      simp
    | succ n =>
      simp only [eval_monomial, derivative_monomial, Nat.add_sub_cancel]
      have hx (x : ℝ) : x * (a * x ^ (n + 1)) = a * x ^ (n + 2) := by rw [pow_succ]; ring
      simp_rw [hx, integral_const_mul, integral_pow_standardGaussian_succ_succ]
      norm_num
      ring

/-- Probabilists' Hermite polynomial over the actual real Gaussian field. -/
noncomputable def gaussianHermite (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

@[simp] theorem gaussianHermite_zero : gaussianHermite 0 = 1 := by
  simp [gaussianHermite]

@[simp] theorem gaussianHermite_one : gaussianHermite 1 = X := by
  simp [gaussianHermite]

theorem gaussianHermite_succ (n : ℕ) :
    gaussianHermite (n + 1) = X * gaussianHermite n - (gaussianHermite n).derivative := by
  unfold gaussianHermite
  rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.derivative_map]

/-- Differentiation lowers the Hermite degree with its exact integer coefficient. -/
theorem gaussianHermite_derivative_succ (n : ℕ) :
    (gaussianHermite (n + 1)).derivative = (n + 1) • gaussianHermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gaussianHermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      map_nsmul]
    rw [mul_smul_comm, add_sub_assoc, ← nsmul_sub, ← gaussianHermite_succ]
    simp only [add_nsmul, one_nsmul, add_comm]

theorem gaussianHermite_eval_mul (n : ℕ) (x : ℝ) :
    x * (gaussianHermite n).eval x = (gaussianHermite (n + 1)).eval x +
      (n : ℝ) * (gaussianHermite (n - 1)).eval x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [gaussianHermite_succ (n + 1), gaussianHermite_derivative_succ n, eval_sub, eval_mul, eval_X]
    rw [show eval x ((n + 1) • gaussianHermite n) = (n + 1) • eval x (gaussianHermite n) from
      map_nsmul (Polynomial.evalRingHom x) _ _]
    rw [nsmul_eq_mul, Nat.add_sub_cancel]
    ring

/-- The vacuum is the unique Hermite monomial with a nonzero Gaussian expectation. -/
theorem integral_gaussianHermite (n : ℕ) :
    ∫ x, (gaussianHermite n).eval x ∂gaussianReal 0 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hint := integral_gaussian_mul_polynomial_integrable (gaussianHermite n)
    simp [gaussianHermite_succ, integral_sub hint
      (integral_gaussian_polynomial_integrable (gaussianHermite n).derivative),
      integral_gaussian_poly_stein]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} {G : ι → Ω → ℝ}

/-- Products of Hermite coordinates have exactly their vacuum coefficient as expectation. -/
theorem integral_gaussianHermite_product (hi : iIndepFun G μ)
    (hg : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) (n : ι → ℕ) :
    ∫ ω, ∏ i, (gaussianHermite (n i)).eval (G i ω) ∂μ = if n = 0 then 1 else 0 := by
  classical
  rw [hi.integral_fun_prod_comp (fun i => (hg i).aemeasurable)
    (fun i => ((gaussianHermite (n i)).continuous.measurable).aestronglyMeasurable)]
  have hmean (i : ι) : (∫ ω, (gaussianHermite (n i)).eval (G i ω) ∂μ) =
      ∫ x, (gaussianHermite (n i)).eval x ∂gaussianReal 0 1 :=
    (hg i).integral_comp ((gaussianHermite (n i)).continuous.measurable.aestronglyMeasurable)
  simp_rw [hmean, integral_gaussianHermite]
  by_cases h : n = 0
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      simpa only [Ne, funext_iff, Pi.zero_apply, not_forall] using h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end WignerDilation.OperatorProofs
