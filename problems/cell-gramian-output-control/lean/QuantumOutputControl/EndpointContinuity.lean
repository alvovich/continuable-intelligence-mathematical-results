import QuantumOutputControl.PhysicalEndpoint

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι j n : Type*} [Fintype ι] [Fintype j] [Fintype n] [DecidableEq n]

private theorem cast_fundamental_sol {A B : ℝ → Matrix n n ℂ} {T : ℝ}
    (h : A = B) (X : FundamentalSolution A 0 T) :
    (h ▸ X : FundamentalSolution B 0 T).sol = X.sol := by
  subst B
  rfl

/-- The actual terminal propagator is Lipschitz in the finite cell-control coordinates. -/
theorem cell_evolution_terminal_continuous
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T) (B : j → Matrix n n ℂ)
    (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) :
    Continuous (fun x ↦ (cellEvolution hT G B A hA x).sol T) := by
  let K : NNReal := ⟨Real.sqrt (T * ∑ k, ‖B k‖ ^ 2), Real.sqrt_nonneg _⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let H := cellHamiltonian G B (x - y)
  let Ay (t : ℝ) := A t + Complex.I • cellHamiltonian G B y t
  have hAy : ∀ᵐ t, t ∈ Icc 0 T → (Ay t)ᴴ = -Ay t := by
    filter_upwards [hAskew] with t ht hmem
    change (A t + Complex.I • cellHamiltonian G B y t)ᴴ =
      -(A t + Complex.I • cellHamiltonian G B y t)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ht hmem,
      cellHamiltonian_hermitian G B hB y, Complex.star_def, Complex.conj_I, neg_smul, neg_add]
  have hcoef : (fun t ↦ A t + Complex.I • cellHamiltonian G B x t) =
      (fun t ↦ Ay t + Complex.I • H t) := by
    funext t
    change A t + Complex.I • cellHamiltonian G B x t =
      A t + Complex.I • cellHamiltonian G B y t + Complex.I • cellHamiltonian G B (x - y) t
    rw [cellHamiltonian_sub, smul_sub]
    abel
  let Y := cellEvolution hT G B A hA y
  let X := cellEvolution hT G B A hA x
  let X' : FundamentalSolution (fun t ↦ Ay t + Complex.I • H t) 0 T := hcoef ▸ X
  have hX : X'.sol = X.sol := cast_fundamental_sol hcoef X
  have hh : ∀ᵐ t, t ∈ Icc 0 T → (H t)ᴴ = H t := Eventually.of_forall fun t _ ↦
    cellHamiltonian_hermitian G B hB (x - y) t
  have hd := schrodinger_terminal_stability hT Y X' hAy
    (cellHamiltonian_integrable G hT B (x - y)) hh
  rw [hX] at hd
  rw [dist_eq_norm, dist_eq_norm]
  refine hd.trans ?_
  have hK : 0 ≤ T * ∑ k, ‖B k‖ ^ 2 := mul_nonneg hT (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  change (∫ t in 0..T, ‖H t‖) ≤ Real.sqrt (T * ∑ k, ‖B k‖ ^ 2) * ‖x - y‖
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, Real.sq_sqrt hK]
  exact cellHamiltonian_mass_sq_bound G hT B (x - y)

end

end QuantumOutputControl
