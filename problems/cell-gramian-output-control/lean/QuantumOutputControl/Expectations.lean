import QuantumOutputControl.SchrodingerBounds

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real expectation of a matrix against the specified quantum state. -/
def stateExpectation (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) : ℝ :=
  (inner ℂ ψ (toLp 2 (A.mulVec (ofLp ψ)) : EuclideanSpace ℂ n)).re

/-- The expectation functional is real-linear and continuous in the operator norm. -/
def expectationCLM (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := stateExpectation ψ
    map_add' := fun A B ↦ by
      simp only [stateExpectation, Matrix.add_mulVec, WithLp.toLp_add, inner_add_right,
        Complex.add_re]
    map_smul' := fun r A ↦ by
      change stateExpectation ψ ((r : ℂ) • A) = r * stateExpectation ψ A
      simp only [stateExpectation, Matrix.smul_mulVec, WithLp.toLp_smul, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }

omit [DecidableEq n] in
@[simp] theorem expectationCLM_apply (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) :
    expectationCLM ψ A = stateExpectation ψ A := rfl

theorem expectation_norm_le (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (A : Matrix n n ℂ) :
    |stateExpectation ψ A| ≤ ‖A‖ :=
  (Complex.abs_re_le_norm _).trans (unit_state_observable A ψ hψ)

/-- The real first-order endpoint readout, before integration over the controls. -/
def firstOrderReadout (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℝ :=
  let M := ContinuousLinearMap.mul ℝ (Matrix n n ℂ)
  (expectationCLM ψ).comp (((M.flip A).comp
    (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap) + M A)

@[simp] theorem firstOrderReadout_apply (ψ : EuclideanSpace ℂ n) (A D : Matrix n n ℂ) :
    firstOrderReadout ψ A D = stateExpectation ψ (Dᴴ * A + A * D) := rfl

/-- Exact real expectation remainder after linearizing around the nominal trajectory. -/
theorem expectation_remainder_bound (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1)
    (D L A : Matrix n n ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hD : ‖D‖ ≤ q) (hDL : ‖D - L‖ ≤ q ^ 2 / 2) :
    |stateExpectation ψ ((1 + D)ᴴ * A * (1 + D) - A) - firstOrderReadout ψ A L| ≤
      2 * ‖A‖ * q ^ 2 := by
  rw [firstOrderReadout_apply, ← expectationCLM_apply, ← expectationCLM_apply, ← map_sub,
    expectationCLM_apply]
  exact (expectation_norm_le ψ hψ _).trans (observable_remainder_bound D L A q hq hD hDL)

/-- Actual real terminal outputs, with the nominal outputs subtracted. -/
def actualTerminalOutput {m : Type*} [Fintype m] (ψ : EuclideanSpace ℂ n)
    (O : m → Matrix n n ℂ) (U V : Matrix n n ℂ) : EuclideanSpace ℝ m :=
  toLp 2 (fun l ↦ stateExpectation ψ (Vᴴ * O l * V - Uᴴ * O l * U))

omit [DecidableEq n] in
/-- Continuity of the physical output in the actual propagated unitary matrix. -/
theorem continuous_actualTerminalOutput {m : Type*} [Fintype m] (ψ : EuclideanSpace ℂ n)
    (O : m → Matrix n n ℂ) (U : Matrix n n ℂ) : Continuous (actualTerminalOutput ψ O U) := by
  classical
  apply (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp
  apply continuous_pi
  intro l
  change Continuous (fun V : Matrix n n ℂ ↦ (expectationCLM ψ)
    (star V * O l * V - Uᴴ * O l * U))
  exact (expectationCLM ψ).continuous.comp
    (((continuous_star.mul continuous_const).mul continuous_id).sub continuous_const)

end

end QuantumOutputControl
