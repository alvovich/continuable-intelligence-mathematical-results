import QuantumOutputControl.PauliGramians
import QuantumOutputControl.PauliFactorization

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

/-- A canonical actual nominal evolution for the three-qubit counterexample. -/
def actualPauliNominalEvolution :
    FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi :=
  Classical.choice (exists_fundamentalSolution Real.pi_pos.le
    (continuous_const.intervalIntegrable 0 Real.pi))

/-- The retained Hamiltonian is the original drift plus the two local real controls. -/
theorem retained_hamiltonian_actual_channels (u v : ℝ) :
    retainedHamiltonian u v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      threeQubitNominalDrift + u • oneQubitAction pauliY 0 + v • oneQubitAction pauliY 1 := by
  simp only [retainedHamiltonian, threeQubitNominalDrift, zero_smul, add_zero,
    oneQubitAction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_kronecker,
    Matrix.smul_kronecker]
  rfl

/-- The fifth original observable is exactly the missing third-qubit Pauli X. -/
theorem fifth_pauli_output_eq_missing : fivePauliOutputs 4 = missingOutput := by
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ pauliX =
    (1 : Matrix PairQubit PairQubit ℂ) ⊗ₖ pauliX
  rw [Matrix.one_kronecker_one]

/-- For every genuine retained-channel evolution, the physical fifth expectation is zero,
including arbitrarily large admissible amplitudes. -/
theorem actual_retained_channel_fifth_expectation_zero {T : ℝ} (hT : 0 ≤ T)
    (u v : ℝ → ℝ)
    (Y : FundamentalSolution
      (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 T)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    stateExpectation qubitInitialState ((Y.sol t)ᴴ * fivePauliOutputs 4 * Y.sol t) = 0 := by
  rw [fifth_pauli_output_eq_missing, real_two_channel_actual_observable_invariant hT u v Y t ht,
    ground_expectation]
  change (missingOutput ((0, 0), 0) ((0, 0), 0)).re = 0
  rw [missing_output_initial, Complex.zero_re]

/-- The original actual finite-grid optimum and its singular top-two selection. -/
theorem actual_pauli_weighted_positive_but_top_two_singular :
    ((2 / 5 : ℝ) • actualPauliCellGramian actualPauliNominalEvolution 0 +
      (2 / 5 : ℝ) • actualPauliCellGramian actualPauliNominalEvolution 1 +
      (1 / 5 : ℝ) • actualPauliCellGramian actualPauliNominalEvolution 2).PosDef ∧
    (actualPauliCellGramian actualPauliNominalEvolution 0 +
      actualPauliCellGramian actualPauliNominalEvolution 1).det = 0 := by
  simp_rw [actual_pauli_cell_gramian_eq]
  simpa only [weightedCellGramian, one_smul, zero_smul, add_zero] using
    weighted_positive_but_top_two_singular

def actualPauliContinuousAllocation (x y z : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  x • actualPauliContinuousGramian actualPauliNominalEvolution 0 +
    y • actualPauliContinuousGramian actualPauliNominalEvolution 1 +
    z • actualPauliContinuousGramian actualPauliNominalEvolution 2

/-- The exact continuous allocation has the same unique optimal weights as the cell model. -/
theorem actual_pauli_continuous_unique_optimum (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    (actualPauliContinuousAllocation x y z).det ≤
      (actualPauliContinuousAllocation (2/5) (2/5) (1/5)).det ∧
    ((actualPauliContinuousAllocation x y z).det =
      (actualPauliContinuousAllocation (2/5) (2/5) (1/5)).det ↔
        x = 2/5 ∧ y = 2/5 ∧ z = 1/5) := by
  simp only [actualPauliContinuousAllocation, actual_pauli_continuous_weighted_determinant]
  have h : 0 < (2 * Real.pi)^4 * (4 * Real.pi) := by positivity
  obtain ⟨hle, he⟩ := allocation_factor_unique_max x y z hx hy hz hs
  exact ⟨mul_le_mul_of_nonneg_left hle h.le, (mul_right_inj' h.ne').trans he⟩

def actualPauliCellAllocation (x y z : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  x • actualPauliCellGramian actualPauliNominalEvolution 0 +
    y • actualPauliCellGramian actualPauliNominalEvolution 1 +
    z • actualPauliCellGramian actualPauliNominalEvolution 2

/-- The numerical weight optimum also holds for the exact actual four-cell Gramians. -/
theorem actual_pauli_cell_unique_optimum (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    (actualPauliCellAllocation x y z).det ≤ (actualPauliCellAllocation (2/5) (2/5) (1/5)).det ∧
    ((actualPauliCellAllocation x y z).det = (actualPauliCellAllocation (2/5) (2/5) (1/5)).det ↔
      x = 2/5 ∧ y = 2/5 ∧ z = 1/5) := by
  simp only [actualPauliCellAllocation, actual_pauli_cell_gramian_eq]
  exact exact_cell_top_weights x y z hx hy hz hs

end

end QuantumOutputControl
