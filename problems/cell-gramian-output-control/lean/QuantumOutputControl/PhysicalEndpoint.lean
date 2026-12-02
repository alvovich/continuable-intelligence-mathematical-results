import QuantumOutputControl.CellControls
import QuantumOutputControl.Expectations

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι j n m : Type*} [Fintype ι] [Fintype j] [Fintype n] [DecidableEq n] [Fintype m]

/-- The actual finite-control propagator obtained from the integrable-coefficient flow. -/
def cellEvolution {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (A : ℝ → Matrix n n ℂ) (hA : IntervalIntegrable A volume 0 T)
    (x : EuclideanSpace ℝ (ι × j)) :
    FundamentalSolution (fun t ↦ A t + Complex.I • cellHamiltonian G B x t) 0 T :=
  Classical.choice (exists_fundamentalSolution hT
    (hA.add ((cellHamiltonian_integrable G hT B x).smul Complex.I)))

/-- The actual first-order integrated increment in the nominal frame. -/
def cellLinearIncrement {T : ℝ} {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (G : ControlGrid ι T) (B : j → Matrix n n ℂ) (x : EuclideanSpace ℝ (ι × j)) :
    Matrix n n ℂ :=
  ∫ t in 0..T, (-Complex.I) • relativeCoefficient U (cellHamiltonian G B x) t

/-- The exact quadratic physical endpoint bound for the stated control energy and observables. -/
theorem physical_endpoint_quadratic
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (x : EuclideanSpace ℝ (ι × j)) :
    ‖actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T) -
      toLp 2 (fun l ↦ firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T)
        (cellLinearIncrement U G B x))‖ ≤
    (2 * T * Real.sqrt (∑ l, ‖O l‖ ^ 2) * (∑ k, ‖B k‖ ^ 2)) * ‖x‖ ^ 2 := by
  let H := cellHamiltonian G B x
  let Y := cellEvolution hT G B A hA x
  have hHerm : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t :=
    Eventually.of_forall fun t _ ↦ cellHamiltonian_hermitian G B hB x t
  obtain ⟨W, hW, hd, hL⟩ := schrodinger_relative_bounds hT U Y hAskew
    (cellHamiltonian_integrable G hT B x) hHerm
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  let D := W.sol T - 1
  let L := cellLinearIncrement U G B x
  let q := ∫ t in 0..T, ‖H t‖
  have hq : 0 ≤ q := intervalIntegral.integral_nonneg_of_forall hT fun s ↦ norm_nonneg (H s)
  have hL' : ‖D - L‖ ≤ q ^ 2 / 2 := hL
  have hD : ‖D‖ ≤ q := hd T ht
  have hD₁ : 1 + D = W.sol T := by dsimp [D]; abel
  let A₀ (l : m) := (U.sol T)ᴴ * O l * U.sol T
  have hA₀ (l : m) : ‖A₀ l‖ = ‖O l‖ := by
    have h := relativeCoefficient_norm hT U hAskew (fun _ ↦ O l) ht
    change ‖U.inv T * O l * U.sol T‖ = _ at h
    rwa [fundamental_inverse_eq_conjTranspose hT U hAskew ht] at h
  let e := actualTerminalOutput ψ O (U.sol T) (Y.sol T) -
    toLp 2 (fun l ↦ firstOrderReadout ψ (A₀ l) L)
  let M : EuclideanSpace ℝ m := toLp 2 (fun l ↦ ‖O l‖)
  have he (l : m) : |e l| ≤ (2 * q ^ 2) * M l := by
    have h := expectation_remainder_bound ψ hψ D L (A₀ l) hq hD hL'
    rw [hD₁, hA₀] at h
    have hY : (Y.sol T)ᴴ * O l * Y.sol T = (W.sol T)ᴴ * A₀ l * W.sol T := by
      rw [hW T ht, Matrix.conjTranspose_mul]
      simp only [A₀, Matrix.mul_assoc]
    change |stateExpectation ψ ((Y.sol T)ᴴ * O l * Y.sol T - A₀ l) -
      firstOrderReadout ψ (A₀ l) L| ≤ 2 * q ^ 2 * ‖O l‖
    rw [hY]
    exact h.trans_eq (by ring)
  have hN := output_vector_quadratic e M (2 * q ^ 2) (by positivity) he
  have hM : ‖M‖ = Real.sqrt (∑ l, ‖O l‖ ^ 2) := by
    have hh := EuclideanSpace.real_norm_sq_eq M
    change ‖M‖ ^ 2 = ∑ l, ‖O l‖ ^ 2 at hh
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  rw [hM] at hN
  have hqB := cellHamiltonian_mass_sq_bound G hT B x
  refine hN.trans ?_
  have h := mul_le_mul_of_nonneg_right hqB
    (show 0 ≤ 2 * Real.sqrt (∑ l, ‖O l‖ ^ 2) by positivity)
  nlinarith only [h]

end

end QuantumOutputControl
