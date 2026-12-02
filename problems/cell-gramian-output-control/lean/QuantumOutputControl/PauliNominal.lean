import QuantumOutputControl.ObservableInvariant
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual constant-coefficient integral solution is the ordinary exponential. -/
theorem fundamental_sol_constant_eq_exp
    (A : Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T)
    (U : FundamentalSolution (fun _ : ℝ ↦ A) 0 T) :
    ∀ t ∈ Icc 0 T, U.sol t = NormedSpace.exp (t • (-A)) := by
  let E (t : ℝ) := NormedSpace.exp (t • (-A))
  have hD (t : ℝ) : HasDerivAt E ((-A) * E t) t :=
    hasDerivAt_exp_smul_const' (-A) t
  have hderiv : deriv E = fun t ↦ (-A) * E t := funext fun t ↦ (hD t).deriv
  have hc : ContDiff ℝ 1 E := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hD t).differentiableAt, ?_⟩
    rw [hderiv]
    exact (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt))
  have hac := U.inv_absCont.mul_ring hc.contDiffOn.absolutelyContinuousOnInterval
  have h0 : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s ↦ U.inv s * E s) 0 t := by
    filter_upwards [U.inv_hasDerivAt] with t ht htT
    rw [uIcc_of_le hT] at htT
    have hd := (ht htT).mul (hD t)
    change HasDerivAt (fun s ↦ U.inv s * E s)
      (U.inv t * A * E t + U.inv t * ((-A) * E t)) t at hd
    rw [show U.inv t * A * E t + U.inv t * ((-A) * E t) = 0 by noncomm_ring] at hd
    exact hd
  obtain ⟨c, h⟩ := hac.const_of_ae_hasDerivAt_zero h0
  have hE0 : E 0 = 1 := by simp [E]
  have hc₀ : c = 1 := by
    have h₀ := h 0 left_mem_uIcc
    rw [fundamental_inverse_initial hT U, hE0, Matrix.one_mul] at h₀
    exact h₀.symm
  intro t ht
  have hs : U.inv t * E t = 1 := (h t (by rwa [uIcc_of_le hT])).trans hc₀
  calc
    U.sol t = U.sol t * (U.inv t * E t) := by rw [hs, Matrix.mul_one]
    _ = E t := by rw [← Matrix.mul_assoc, U.sol_mul_inv t ht, Matrix.one_mul]

def pauliBitSign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

def pauliDriftDiagonal (i : TripleQubit) : ℂ :=
  pauliBitSign i.1.1 + pauliBitSign i.1.2

def threeQubitNominalDrift : Matrix TripleQubit TripleQubit ℂ :=
  retainedHamiltonian 0 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

def threeQubitPhase (t : ℝ) (i : TripleQubit) : ℂ :=
  Complex.exp ((t : ℂ) * (-Complex.I * pauliDriftDiagonal i))

private theorem pauliZ_eq_diagonal : pauliZ = diagonal pauliBitSign := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliBitSign]

/-- Literal diagonalization of the two drift qubits in the computational basis. -/
theorem threeQubitNominalDrift_diagonal :
    threeQubitNominalDrift = diagonal pauliDriftDiagonal := by
  have hp : retainedHamiltonian 0 0 = diagonal
      (fun i : PairQubit ↦ pauliBitSign i.1 + pauliBitSign i.2) := by
    unfold retainedHamiltonian
    simp only [zero_smul, add_zero, pauliZ_eq_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, mul_one, one_mul]
    rw [← Matrix.diagonal_add]
  unfold threeQubitNominalDrift
  rw [hp, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext t
  simp only [pauliDriftDiagonal, mul_one]

/-- The actual nominal evolution acts by the explicit Pauli drift phases. -/
theorem threeQubitNominal_sol_eq_diagonal {T : ℝ} (hT : 0 ≤ T)
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 T) :
    ∀ t ∈ Icc 0 T, U.sol t = diagonal (threeQubitPhase t) := by
  intro t ht
  rw [fundamental_sol_constant_eq_exp _ hT U t ht, threeQubitNominalDrift_diagonal,
    ← neg_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp only [threeQubitPhase, Pi.smul_apply, Pi.coe_exp, Complex.exp_eq_exp_ℂ,
    Complex.real_smul, smul_eq_mul]

/-- Over the stated horizon the nominal terminal evolution is exactly the identity. -/
theorem threeQubitNominal_terminal
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi) :
    U.sol Real.pi = 1 := by
  rw [threeQubitNominal_sol_eq_diagonal Real.pi_pos.le U _ ⟨Real.pi_pos.le, le_rfl⟩,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  have hi : pauliDriftDiagonal i = 2 ∨ pauliDriftDiagonal i = 0 ∨
      pauliDriftDiagonal i = -2 := by
    obtain ⟨⟨a, b⟩, c⟩ := i
    fin_cases a <;> fin_cases b <;> norm_num [pauliDriftDiagonal, pauliBitSign]
  rcases hi with hi | hi | hi
  · rw [threeQubitPhase, hi, show (↑Real.pi : ℂ) * (-Complex.I * 2) =
      -(2 * Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  · rw [threeQubitPhase, hi, mul_zero, mul_zero, Complex.exp_zero]
  · rw [threeQubitPhase, hi, show (↑Real.pi : ℂ) * (-Complex.I * -2) =
      2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]

end

end QuantumOutputControl
