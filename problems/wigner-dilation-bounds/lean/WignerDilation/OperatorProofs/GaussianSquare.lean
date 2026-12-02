import Mathlib.Probability.Distributions.Gaussian.Real

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

private noncomputable def normalMgf (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

private theorem differentiableAt_normalMgf (t : ℝ) : DifferentiableAt ℝ normalMgf t := by
  unfold normalMgf
  fun_prop

private theorem deriv_normalMgf : deriv normalMgf = fun t ↦ t * normalMgf t := by
  funext t
  change deriv (fun t ↦ Real.exp (t ^ 2 / 2)) t = t * Real.exp (t ^ 2 / 2)
  rw [_root_.deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, deriv_id'', mul_one]
  ring

private theorem deriv_normalMgf_mul (p : ℝ → ℝ) (hp : Differentiable ℝ p) :
    deriv (fun t ↦ p t * normalMgf t) = fun t ↦ (deriv p t + p t * t) * normalMgf t := by
  funext t
  rw [deriv_fun_mul (hp t) (differentiableAt_normalMgf t), deriv_normalMgf]
  ring

private theorem normalMgf_at_zero : normalMgf 0 = 1 := by simp [normalMgf]

private theorem iteratedDeriv_normalMgf_two :
    iteratedDeriv 2 normalMgf = fun t ↦ (1 + t ^ 2) * normalMgf t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_normalMgf, deriv_normalMgf_mul _ (by fun_prop)]
  funext t
  simp [pow_two]

private theorem iteratedDeriv_normalMgf_three :
    iteratedDeriv 3 normalMgf = fun t ↦ (3 * t + t ^ 3) * normalMgf t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMgf_two, deriv_normalMgf_mul _ (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_pow (by fun_prop)]
  simp only [deriv_const', Nat.cast_ofNat, Nat.reduceSub, pow_one, deriv_id'', mul_one, zero_add]
  ring

private theorem iteratedDeriv_normalMgf_four :
    iteratedDeriv 4 normalMgf = fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * normalMgf t := by
  rw [iteratedDeriv_succ, iteratedDeriv_normalMgf_three, deriv_normalMgf_mul _ (by fun_prop)]
  funext t
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop) (by fun_prop),
    deriv_fun_pow (by fun_prop)]
  simp only [deriv_const', zero_mul, deriv_id'', mul_one, zero_add, Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem mgf_standardGaussian : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = normalMgf := by
  unfold normalMgf
  simpa only [zero_mul, zero_add, NNReal.coe_one, one_mul] using
    mgf_fun_id_gaussianReal (μ := 0) (v := 1)

/-- Exact second moment of the standard real Gaussian. -/
theorem integral_sq_standardGaussian : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  change ∫ x, ((fun y : ℝ ↦ y) ^ 2) x ∂gaussianReal 0 1 = 1
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_standardGaussian, iteratedDeriv_normalMgf_two]
  simp [normalMgf_at_zero]

/-- Exact fourth moment of the standard real Gaussian. -/
theorem integral_fourth_standardGaussian : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  change ∫ x, ((fun y : ℝ ↦ y) ^ 4) x ∂gaussianReal 0 1 = 3
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_standardGaussian, iteratedDeriv_normalMgf_four]
  simp [normalMgf_at_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem memLp_sq_of_standardGaussian (hX : HasLaw X (gaussianReal 0 1) μ) :
    MemLp (fun ω ↦ X ω ^ 2) 2 μ := by
  have hx : MemLp X 4 μ := by
    rw [← Function.id_comp X, ← memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable,
      hX.map_eq]
    exact memLp_id_gaussianReal' 4 (by norm_num)
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h⟩
  simpa only [Pi.mul_def, pow_two] using hx.mul hx

theorem integral_sq_of_standardGaussian (hX : HasLaw X (gaussianReal 0 1) μ) :
    ∫ ω, X ω ^ 2 ∂μ = 1 := by
  exact (hX.integral_comp (f := fun x ↦ x ^ 2) (by fun_prop)).trans integral_sq_standardGaussian

theorem variance_sq_of_standardGaussian [IsProbabilityMeasure μ]
    (hX : HasLaw X (gaussianReal 0 1) μ) :
    Var[fun ω ↦ X ω ^ 2; μ] = 2 := by
  rw [variance_eq_sub (memLp_sq_of_standardGaussian hX), integral_sq_of_standardGaussian hX]
  change (∫ ω, (X ω ^ 2) ^ 2 ∂μ) - (1 : ℝ) ^ 2 = 2
  simp only [← pow_mul, Nat.reduceMul]
  have hFourth : ∫ ω, X ω ^ 4 ∂μ = 3 :=
    (hX.integral_comp (f := fun x ↦ x ^ 4) (by fun_prop)).trans integral_fourth_standardGaussian
  rw [hFourth]
  norm_num

end WignerDilation.OperatorProofs
