import QuantumOutputControl.PauliResponse

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

private theorem actual_kernel_cell_eq {U :
    FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi}
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ Real.pi) (k : Fin 3) (l : Fin 5) :
    (∫ t in a..b, terminalKernel U qubitInitialState
      fivePauliOutputs (oneQubitAction pauliY) l k t) =
      ∫ t in a..b, exactPauliKernels k l t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun t ht ↦ actual_five_pauli_kernels U t ⟨ha.trans ht.1, ht.2.trans hb⟩ l k

/-- The cell averages used in the original ranking obstruction come from the actual Pauli flow. -/
theorem actual_pauli_cell_average
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (k : Fin 3) (l : Fin 5) (q : Fin 4) :
    cellAverage (terminalKernel U qubitInitialState fivePauliOutputs (oneQubitAction pauliY) l k)
      (gridTime q.castSucc) (gridTime q.succ) = witnessCellAverage k l q := by
  have hab : gridTime q.castSucc ≤ gridTime q.succ := by
    linarith [grid_cell_length q, Real.pi_pos]
  have ha : 0 ≤ gridTime q.castSucc := by rw [gridTime_eq]; positivity
  have hb : gridTime q.succ ≤ Real.pi := by
    rw [gridTime_eq]
    have hq : q.succ.val ≤ 4 := by have := q.succ.isLt; omega
    have hR : (q.succ.val : ℝ) ≤ 4 := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_right hR Real.pi_nonneg]
  have h := actual_kernel_cell_eq (U := U) hab ha hb k l
  rw [cellAverage, h, ← cellAverage]
  have hcos := (grid_kernel_averages q).1
  have hsin := (grid_kernel_averages q).2
  have h0 : cellAverage (fun _ ↦ 0) (gridTime q.castSucc) (gridTime q.succ) = 0 := by
    simp [cellAverage]
  have h2 : cellAverage (fun _ ↦ 2) (gridTime q.castSucc) (gridTime q.succ) = 2 := by
    rw [cellAverage, intervalIntegral.integral_const, smul_eq_mul, grid_cell_length q]
    field_simp [Real.pi_ne_zero]
  fin_cases k <;> fin_cases l <;>
    first | exact hcos | exact hsin | exact h0 | exact h2

private theorem cosine_square_total :
    (∫ t in 0..Real.pi, (2 * Real.cos (2 * t)) * (2 * Real.cos (2 * t))) = 2 * Real.pi := by
  rw [show (fun t : ℝ ↦ (2 * Real.cos (2 * t)) * (2 * Real.cos (2 * t))) =
      (fun t : ℝ ↦ 4 * (fun u : ℝ ↦ Real.cos u ^ 2) (2 * t)) by funext t; dsimp only; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.cos u ^ 2) (by norm_num : (2 : ℝ) ≠ 0), integral_cos_sq]
  simp only [mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
    sub_zero, zero_add, smul_eq_mul]
  ring

private theorem sine_square_total :
    (∫ t in 0..Real.pi, (-2 * Real.sin (2 * t)) * (-2 * Real.sin (2 * t))) = 2 * Real.pi := by
  rw [show (fun t : ℝ ↦ (-2 * Real.sin (2 * t)) * (-2 * Real.sin (2 * t))) =
      (fun t : ℝ ↦ 4 * (fun u : ℝ ↦ Real.sin u ^ 2) (2 * t)) by funext t; dsimp only; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sin u ^ 2) (by norm_num : (2 : ℝ) ≠ 0), integral_sin_sq]
  simp only [mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
    zero_mul, sub_zero, zero_add, smul_eq_mul]
  ring

private theorem cosine_sine_total :
    (∫ t in 0..Real.pi, (2 * Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) = 0 := by
  rw [show (fun t : ℝ ↦ (2 * Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) =
      (fun t : ℝ ↦ -4 * (fun u : ℝ ↦ Real.sin u * Real.cos u) (2 * t)) by
        funext t; dsimp only; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sin u * Real.cos u) (by norm_num : (2 : ℝ) ≠ 0), integral_sin_mul_cos₁]
  simp [Real.sin_two_pi]

private theorem sine_cosine_total :
    (∫ t in 0..Real.pi, (-2 * Real.sin (2 * t)) * (2 * Real.cos (2 * t))) = 0 := by
  simpa only [mul_comm (-2 * Real.sin _) (2 * Real.cos _)] using cosine_sine_total

private theorem sine_square_positive_total :
    (∫ t in 0..Real.pi, (2 * Real.sin (2 * t)) * (2 * Real.sin (2 * t))) = 2 * Real.pi := by
  convert sine_square_total using 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private theorem cosine_sine_positive_total :
    (∫ t in 0..Real.pi, (2 * Real.cos (2 * t)) * (2 * Real.sin (2 * t))) = 0 := by
  have h : (∫ t in 0..Real.pi, (2 * Real.cos (2 * t)) * (2 * Real.sin (2 * t))) =
      -(∫ t in 0..Real.pi, (2 * Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h, cosine_sine_total, neg_zero]

private theorem sine_cosine_positive_total :
    (∫ t in 0..Real.pi, (2 * Real.sin (2 * t)) * (2 * Real.cos (2 * t))) = 0 := by
  simpa only [mul_comm (2 * Real.sin _) (2 * Real.cos _)] using cosine_sine_positive_total

/-- The original continuous-channel Gramian, assembled from the actual terminal kernels. -/
def actualPauliContinuousGramian
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun a b ↦ ∫ t in 0..Real.pi,
    terminalKernel U qubitInitialState fivePauliOutputs (oneQubitAction pauliY) a k t *
    terminalKernel U qubitInitialState fivePauliOutputs (oneQubitAction pauliY) b k t

/-- The exact continuous three-channel blocks from the actual Pauli Hamiltonian. -/
theorem actual_pauli_continuous_gramian_exact
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (k : Fin 3) :
    actualPauliContinuousGramian U k = diagonal
      ((![![2 * Real.pi, 2 * Real.pi, 0, 0, 0],
          ![0, 0, 2 * Real.pi, 2 * Real.pi, 0],
          ![0, 0, 0, 0, 4 * Real.pi] ] : Fin 3 → Fin 5 → ℝ) k) := by
  ext a b
  have h : actualPauliContinuousGramian U k a b =
      ∫ t in 0..Real.pi, exactPauliKernels k a t * exactPauliKernels k b t := by
    unfold actualPauliContinuousGramian
    rw [Matrix.of_apply]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_pos.le]
    exact fun t ht ↦ congrArg₂ (· * ·) (actual_five_pauli_kernels U t ht a k)
      (actual_five_pauli_kernels U t ht b k)
  rw [h]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp only [exactPauliKernels, Matrix.diagonal_apply] <;>
    norm_num [Fin.ext_iff, intervalIntegral.integral_const] <;>
    first
    | exact cosine_square_total
    | exact sine_square_positive_total
    | exact cosine_sine_positive_total
    | exact sine_cosine_positive_total
    | exact cosine_sine_total
    | exact sine_cosine_total
    | exact sine_square_total
    | ring

/-- Exact corresponding orthonormal-coordinate Gramian on the four prescribed cells. -/
def actualPauliCellGramian
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  gramian (cellMatrix (fun q : Fin 4 ↦ gridTime q.succ - gridTime q.castSucc)
    (fun l (q : Fin 4) ↦ cellAverage (terminalKernel U qubitInitialState fivePauliOutputs
      (oneQubitAction pauliY) l k) (gridTime q.castSucc) (gridTime q.succ)))

theorem actual_pauli_cell_gramian_eq
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (k : Fin 3) : actualPauliCellGramian U k = witnessCellGramian k := by
  unfold actualPauliCellGramian witnessCellGramian
  rw [show (fun q : Fin 4 ↦ gridTime q.succ - gridTime q.castSucc) =
    (fun _ : Fin 4 ↦ Real.pi / 4) from funext grid_cell_length]
  have h := funext fun l : Fin 5 ↦ funext fun q : Fin 4 ↦ actual_pauli_cell_average U k l q
  rw [h]

/-- The continuous allocation has the exact same factor, with its physical constant. -/
theorem actual_pauli_continuous_weighted_determinant
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (x y z : ℝ) :
    (x • actualPauliContinuousGramian U 0 + y • actualPauliContinuousGramian U 1 +
      z • actualPauliContinuousGramian U 2).det =
      (2 * Real.pi) ^ 4 * (4 * Real.pi) * allocationFactor x y z := by
  have h : x • actualPauliContinuousGramian U 0 + y • actualPauliContinuousGramian U 1 +
      z • actualPauliContinuousGramian U 2 =
      diagonal (![2 * Real.pi * x, 2 * Real.pi * x, 2 * Real.pi * y, 2 * Real.pi * y,
        4 * Real.pi * z] : Fin 5 → ℝ) := by
    rw [actual_pauli_continuous_gramian_exact, actual_pauli_continuous_gramian_exact,
      actual_pauli_continuous_gramian_exact]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four] <;> ring
  rw [h, weighted_block_determinant]

end

end QuantumOutputControl
