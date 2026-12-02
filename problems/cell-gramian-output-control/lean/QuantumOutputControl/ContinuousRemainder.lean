import QuantumOutputControl.ContinuousControl

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {j m n : Type*} [Fintype j] [Fintype m] [Fintype n] [DecidableEq n]

private theorem cast_evolution_sol {A B : ℝ → Matrix n n ℂ} {T : ℝ}
    (h : A = B) (X : FundamentalSolution A 0 T) :
    (h ▸ X : FundamentalSolution B 0 T).sol = X.sol := by
  subst B
  rfl

/-- Actual first-order terminal readout on an unrestricted continuous real perturbation. -/
def unrestrictedFirstOrder {T : ℝ} {A : ℝ → Matrix n n ℂ} (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (O : m → Matrix n n ℂ) (B : j → Matrix n n ℂ)
    (v : ℝ → EuclideanSpace ℝ j) : EuclideanSpace ℝ m :=
  let L := ∫ t in 0..T, (-Complex.I) • relativeCoefficient U (continuousControlHamiltonian B v) t
  toLp 2 (fun l ↦ firstOrderReadout ψ ((U.sol T)ᴴ * O l * U.sol T) L)

/-- The exact quadratic output error bound for an unrestricted continuous perturbation. -/
theorem unrestricted_endpoint_quadratic {T : ℝ} (hT : 0 < T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (v : ℝ → EuclideanSpace ℝ j) (hv : Continuous v) :
    ‖actualTerminalOutput ψ O (U.sol T) ((continuousControlEvolution hT.le B A hA v hv).sol T) -
      unrestrictedFirstOrder U ψ O B v‖ ≤
      cellRemainderConstant T O B * (∫ t in 0..T, ‖v t‖ ^ 2) := by
  let H := continuousControlHamiltonian B v
  let Y := continuousControlEvolution hT.le B A hA v hv
  have hHerm : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t :=
    Eventually.of_forall fun t _ ↦ continuousControlHamiltonian_hermitian B hB v t
  have hHi : IntervalIntegrable H volume 0 T :=
    (continuousControlHamiltonian_continuous B v hv).intervalIntegrable _ _
  obtain ⟨W, hW, hd, hL⟩ := schrodinger_relative_bounds hT.le U Y hAskew hHi hHerm
  have ht : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  let D := W.sol T - 1
  let L := ∫ t in 0..T, (-Complex.I) • relativeCoefficient U H t
  let q := ∫ t in 0..T, ‖H t‖
  have hq : 0 ≤ q := intervalIntegral.integral_nonneg_of_forall hT.le fun s ↦ norm_nonneg (H s)
  have hL' : ‖D - L‖ ≤ q ^ 2 / 2 := hL
  have hD : ‖D‖ ≤ q := hd T ht
  have hD₁ : 1 + D = W.sol T := by dsimp [D]; abel
  let A₀ (l : m) := (U.sol T)ᴴ * O l * U.sol T
  let e := actualTerminalOutput ψ O (U.sol T) (Y.sol T) - unrestrictedFirstOrder U ψ O B v
  let M : EuclideanSpace ℝ m := toLp 2 (fun l ↦ ‖O l‖)
  have hA₀ (l : m) : ‖A₀ l‖ = ‖O l‖ := by
    have h := relativeCoefficient_norm hT.le U hAskew (fun _ ↦ O l) ht
    change ‖U.inv T * O l * U.sol T‖ = _ at h
    rwa [fundamental_inverse_eq_conjTranspose hT.le U hAskew ht] at h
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
  refine hN.trans ?_
  have h := mul_le_mul_of_nonneg_right (continuousControl_mass_sq_bound hT B v hv)
    (show 0 ≤ 2 * Real.sqrt (∑ l, ‖O l‖ ^ 2) by positivity)
  unfold cellRemainderConstant
  nlinarith only [h]

/-- The actual continuous-control perturbation changes the terminal propagator by at most the
integrated Hamiltonian difference. -/
theorem unrestricted_terminal_stability {T : ℝ} (hT : 0 ≤ T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t)
    (u v : ℝ → EuclideanSpace ℝ j) (hu : Continuous u) (hv : Continuous v) :
    ‖(continuousControlEvolution hT B A hA u hu).sol T -
      (continuousControlEvolution hT B A hA v hv).sol T‖ ≤
      ∫ t in 0..T, ‖continuousControlHamiltonian B (fun s ↦ u s - v s) t‖ := by
  let H := continuousControlHamiltonian B (fun s ↦ u s - v s)
  let Av (t : ℝ) := A t + Complex.I • continuousControlHamiltonian B v t
  have hAv : ∀ᵐ t, t ∈ Icc 0 T → (Av t)ᴴ = -Av t := by
    filter_upwards [hAskew] with t ht hmem
    change (A t + Complex.I • continuousControlHamiltonian B v t)ᴴ =
      -(A t + Complex.I • continuousControlHamiltonian B v t)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ht hmem,
      continuousControlHamiltonian_hermitian B hB v, Complex.star_def, Complex.conj_I,
      neg_smul, neg_add]
  have hcoef : (fun t ↦ A t + Complex.I • continuousControlHamiltonian B u t) =
      (fun t ↦ Av t + Complex.I • H t) := by
    funext t
    change A t + Complex.I • continuousControlHamiltonian B u t =
      A t + Complex.I • continuousControlHamiltonian B v t +
      Complex.I • continuousControlHamiltonian B (fun s ↦ u s - v s) t
    rw [continuousControlHamiltonian_sub, smul_sub]
    abel
  let Y := continuousControlEvolution hT B A hA v hv
  let X := continuousControlEvolution hT B A hA u hu
  let X' : FundamentalSolution (fun t ↦ Av t + Complex.I • H t) 0 T := hcoef ▸ X
  have hX : X'.sol = X.sol := cast_evolution_sol hcoef X
  have hh : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t := Eventually.of_forall fun t _ ↦
    continuousControlHamiltonian_hermitian B hB (fun s ↦ u s - v s) t
  have hd := schrodinger_terminal_stability hT Y X' hAv
    ((continuousControlHamiltonian_continuous B _ (hu.sub hv)).intervalIntegrable _ _) hh
  rwa [hX] at hd

end

end QuantumOutputControl
