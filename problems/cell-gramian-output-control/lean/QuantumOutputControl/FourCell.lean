import QuantumOutputControl.Cells
import QuantumOutputControl.Variance
import QuantumOutputControl.Witness
import Mathlib.Algebra.Order.Star.Real

/-! # Exact selected and weighted Gramians on the three-qubit four-cell grid -/

namespace QuantumOutputControl

open Matrix
open scoped BigOperators Matrix Kronecker Interval

/-- Times \(q\pi/4\), including both endpoints, in the five-output witness. -/
noncomputable def gridTime : Fin 5 → ℝ := ![0, Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4, Real.pi]

private def cosineSigns : Fin 4 → ℝ := ![1, -1, -1, 1]
private def sineSigns : Fin 4 → ℝ := ![-1, -1, 1, 1]

theorem gridTime_eq (i : Fin 5) : gridTime i = (i.val : ℝ) * Real.pi / 4 := by
  fin_cases i <;> norm_num [gridTime]
  ring

theorem grid_cell_length (q : Fin 4) : gridTime q.succ - gridTime q.castSucc = Real.pi / 4 := by
  simp only [gridTime_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Both displayed cell means are the exact averages of the Pauli response kernels. -/
theorem grid_kernel_averages (q : Fin 4) :
    cellAverage (fun t => 2 * Real.cos (2 * t)) (gridTime q.castSucc) (gridTime q.succ) =
      (4 / Real.pi) * cosineSigns q ∧
    cellAverage (fun t => -2 * Real.sin (2 * t)) (gridTime q.castSucc) (gridTime q.succ) =
      (4 / Real.pi) * sineSigns q := by
  rcases four_cell_integrals with ⟨c0,s0,c1,s1,c2,s2,c3,s3⟩
  have hc : (∫ t in gridTime q.castSucc..gridTime q.succ, 2 * Real.cos (2 * t)) =
      cosineSigns q := by
    fin_cases q
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have hs : (∫ t in gridTime q.castSucc..gridTime q.succ, -2 * Real.sin (2 * t)) =
      sineSigns q := by
    fin_cases q
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  constructor
  · rw [cellAverage, grid_cell_length, hc]
    field_simp [Real.pi_ne_zero]
  · rw [cellAverage, grid_cell_length, hs]
    field_simp [Real.pi_ne_zero]

/-- Column for one of the three channels and one of the four equal cells. -/
noncomputable def witnessCellAverage (j : Fin 3) (i : Fin 5) (q : Fin 4) : ℝ :=
  (![![(4 / Real.pi) * cosineSigns q, (4 / Real.pi) * sineSigns q, 0, 0, 0],
     ![0, 0, (4 / Real.pi) * cosineSigns q, (4 / Real.pi) * sineSigns q, 0],
     ![0, 0, 0, 0, 2] ] : Fin 3 → Fin 5 → ℝ) j i

noncomputable def witnessCellGramian (j : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  gramian (cellMatrix (fun _ : Fin 4 => Real.pi / 4) (witnessCellAverage j))

theorem witness_cell_gramian_exact (j : Fin 3) :
    witnessCellGramian j = Matrix.diagonal
      ((![![16 / Real.pi, 16 / Real.pi, 0, 0, 0],
          ![0, 0, 16 / Real.pi, 16 / Real.pi, 0],
          ![0, 0, 0, 0, 4 * Real.pi] ] : Fin 3 → Fin 5 → ℝ) j) := by
  ext a b
  change gramian (cellMatrix _ _) a b = _
  rw [cell_gramian_entry _ _ (fun _ => by positivity)]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four, witnessCellAverage, cosineSigns, sineSigns,
      Matrix.diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    field_simp [Real.pi_ne_zero] <;> ring

noncomputable def weightedCellGramian (x y z : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  x • witnessCellGramian 0 + y • witnessCellGramian 1 + z • witnessCellGramian 2

theorem weighted_cell_gramian_exact (x y z : ℝ) :
    weightedCellGramian x y z = Matrix.diagonal
      (![16 / Real.pi * x, 16 / Real.pi * x, 16 / Real.pi * y, 16 / Real.pi * y,
          4 * Real.pi * z] : Fin 5 → ℝ) := by
  rw [weightedCellGramian, witness_cell_gramian_exact, witness_cell_gramian_exact,
    witness_cell_gramian_exact]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four] <;> ring

theorem weighted_cell_gramian_determinant (x y z : ℝ) :
    (weightedCellGramian x y z).det =
      (16 / Real.pi)^4 * (4 * Real.pi) * allocationFactor x y z := by
  rw [weighted_cell_gramian_exact, weighted_block_determinant]

theorem exact_cell_top_weights (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 1) :
    (weightedCellGramian x y z).det ≤ (weightedCellGramian (2/5) (2/5) (1/5)).det ∧
    ((weightedCellGramian x y z).det = (weightedCellGramian (2/5) (2/5) (1/5)).det ↔
      x = 2/5 ∧ y = 2/5 ∧ z = 1/5) := by
  simp only [weighted_cell_gramian_determinant]
  have h : 0 < (16 / Real.pi)^4 * (4 * Real.pi) := by positivity
  obtain ⟨hle, he⟩ := allocation_factor_unique_max x y z hx hy hz hs
  exact ⟨mul_le_mul_of_nonneg_left hle h.le, (mul_right_inj' h.ne').trans he⟩

/-- The weighted Gramian is positive definite, while the first two channels give a singular sum. -/
theorem weighted_positive_but_top_two_singular :
    (weightedCellGramian (2/5) (2/5) (1/5)).PosDef ∧
      (weightedCellGramian 1 1 0).det = 0 := by
  constructor
  · rw [weighted_cell_gramian_exact]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;>
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> positivity
  · simp [weighted_cell_gramian_determinant, allocationFactor]

theorem missing_terminal_expectation (U : Matrix PairQubit PairQubit ℂ)
    (hU : Uᴴ * U = 1) :
    ((U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * missingOutput *
      (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ((0,0),0) ((0,0),0) = 0 := by
  rw [tensor_propagator_preserves_output U hU, missing_output_initial]

end QuantumOutputControl
