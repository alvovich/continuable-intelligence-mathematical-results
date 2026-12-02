import QuantumOutputControl.PauliCase

/-! # Every pair of channels lacks an output block

Section 3, last sentence: in the three-qubit example each pair of the three channels lacks at
least one of the three output blocks `(X₁, Y₁)`, `(X₂, Y₂)`, `X₃`. For the exact four-cell
Gramians, the pair `{1, 2}` has zero row `X₃`, the pair `{1, 3}` has zero rows `X₂, Y₂`, the pair
`{2, 3}` has zero rows `X₁, Y₁`, and every two-channel cell Gramian is singular. Channels and
output coordinates are indexed from zero in Lean. -/

namespace QuantumOutputControl

open Matrix
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

variable (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)

theorem pair_cell_gramians_eq :
    actualPauliCellGramian U 0 + actualPauliCellGramian U 1 = weightedCellGramian 1 1 0 ∧
    actualPauliCellGramian U 0 + actualPauliCellGramian U 2 = weightedCellGramian 1 0 1 ∧
    actualPauliCellGramian U 1 + actualPauliCellGramian U 2 = weightedCellGramian 0 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [actual_pauli_cell_gramian_eq, weightedCellGramian]

/-- **Each pair lacks an output block.** The row of the missing block vanishes in every
two-channel four-cell Gramian. -/
theorem pair_cell_gramians_missing_block (c : Fin 5) :
    (actualPauliCellGramian U 0 + actualPauliCellGramian U 1) 4 c = 0 ∧
    (actualPauliCellGramian U 0 + actualPauliCellGramian U 2) 2 c = 0 ∧
    (actualPauliCellGramian U 0 + actualPauliCellGramian U 2) 3 c = 0 ∧
    (actualPauliCellGramian U 1 + actualPauliCellGramian U 2) 0 c = 0 ∧
    (actualPauliCellGramian U 1 + actualPauliCellGramian U 2) 1 c = 0 := by
  obtain ⟨h01, h02, h12⟩ := pair_cell_gramians_eq U
  rw [h01, h02, h12, weighted_cell_gramian_exact, weighted_cell_gramian_exact,
    weighted_cell_gramian_exact]
  simp [Matrix.diagonal_apply]

/-- **Every two-channel cell Gramian is singular.** -/
theorem pair_cell_gramians_singular :
    (actualPauliCellGramian U 0 + actualPauliCellGramian U 1).det = 0 ∧
    (actualPauliCellGramian U 0 + actualPauliCellGramian U 2).det = 0 ∧
    (actualPauliCellGramian U 1 + actualPauliCellGramian U 2).det = 0 := by
  obtain ⟨h01, h02, h12⟩ := pair_cell_gramians_eq U
  rw [h01, h02, h12, weighted_cell_gramian_determinant, weighted_cell_gramian_determinant,
    weighted_cell_gramian_determinant]
  simp [allocationFactor]

end

end QuantumOutputControl
