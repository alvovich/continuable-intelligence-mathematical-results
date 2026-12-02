import QuantumOutputControl.PauliColumns
import QuantumOutputControl.FourCell

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

def qubitInitialState : EuclideanSpace ℂ TripleQubit :=
  PiLp.single 2 qubitGround (1 : ℂ)

theorem qubitInitialState_unit : ‖qubitInitialState‖ = 1 := by
  rw [qubitInitialState, PiLp.norm_single, norm_one]

theorem ground_expectation (A : Matrix TripleQubit TripleQubit ℂ) :
    stateExpectation qubitInitialState A = (A qubitGround qubitGround).re := by
  unfold stateExpectation qubitInitialState
  rw [EuclideanSpace.inner_single_left]
  change (star (1 : ℂ) * (A *ᵥ Pi.single qubitGround 1) qubitGround).re = _
  rw [star_one, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]

private theorem response_from_ground {O V : Matrix TripleQubit TripleQubit ℂ}
    (hO : Oᴴ = O) (hV : Vᴴ = V) :
    stateExpectation qubitInitialState (Complex.I • (V * O - O * V)) =
      2 * ((O * V) qubitGround qubitGround).im := by
  have he : V * O = (O * V)ᴴ := by rw [Matrix.conjTranspose_mul, hO, hV]
  rw [ground_expectation, he]
  let z := (O * V) qubitGround qubitGround
  change (Complex.I * (star z - z)).re = 2 * z.im
  rw [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.sub_im,
    Complex.star_def, Complex.conj_im]
  ring

private theorem response_product_ground (O : Matrix TripleQubit TripleQubit ℂ) (t : ℝ)
    (k : Fin 3) :
    (O * interactionPauliY t k) qubitGround qubitGround =
      O qubitGround (qubitFlip k) * pauliResponseCoefficient t k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single (qubitFlip k) ?_ ?_ |>.trans ?_
  · intro i _ hi
    rw [interactionPauliY_col_ground, if_neg hi, mul_zero]
  · simp
  · rw [interactionPauliY_col_ground, if_pos rfl]

private theorem actual_pauli_kernel_from_interaction
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (O : Matrix TripleQubit TripleQubit ℂ) (hO : Oᴴ = O) (t : ℝ) (ht : t ∈ Icc 0 Real.pi)
    (k : Fin 3) :
    terminalKernel U qubitInitialState (fun _ : Unit ↦ O) (oneQubitAction pauliY) () k t =
      2 * (O qubitGround (qubitFlip k) * pauliResponseCoefficient t k).im := by
  have hS : ∀ᵐ s, s ∈ Icc (0 : ℝ) Real.pi →
      (Complex.I • threeQubitNominalDrift)ᴴ = -(Complex.I • threeQubitNominalDrift) :=
    schrodinger_coefficient_skew (Eventually.of_forall fun _ _ ↦ retained_hamiltonian_hermitian 0 0)
  rw [terminalKernel_eq_commutator Real.pi_pos.le U hS _ _ _
      (oneQubitAction_hermitian pauliY pauliY_is_hermitian) _ _ ht]
  rw [threeQubitNominal_terminal U, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    threeQubitNominal_sol_eq_diagonal Real.pi_pos.le U t ht]
  change stateExpectation qubitInitialState
      (Complex.I • (interactionPauliY t k * O - O * interactionPauliY t k)) = _
  rw [response_from_ground hO (interactionPauliY_hermitian t k), response_product_ground]

/-- Every physical X response of the three-channel example, including zero cross-terms. -/
theorem actual_pauli_X_kernel
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (t : ℝ) (ht : t ∈ Icc 0 Real.pi) (l k : Fin 3) :
    terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliX l)
      (oneQubitAction pauliY) () k t =
      if l = k then (if k = 2 then 2 else 2 * Real.cos (2 * t)) else 0 := by
  rw [actual_pauli_kernel_from_interaction U _ (oneQubitAction_hermitian _ pauliX_is_hermitian l)
    t ht k, localX_row_ground]
  by_cases hl : l = k
  · subst l
    rw [if_pos rfl, if_pos rfl, one_mul, pauliResponseCoefficient]
    split_ifs with hk
    · simp
    · simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · have hne : qubitFlip k ≠ qubitFlip l := fun h ↦ hl (qubitFlip_injective h).symm
    rw [if_neg hl, if_neg hne, zero_mul, Complex.zero_im, mul_zero]

/-- Every physical Y response, including the negative sign in the sine kernel. -/
theorem actual_pauli_Y_kernel
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (t : ℝ) (ht : t ∈ Icc 0 Real.pi) (l k : Fin 3) :
    terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliY l)
      (oneQubitAction pauliY) () k t =
      if l = k then (if k = 2 then 0 else -2 * Real.sin (2 * t)) else 0 := by
  rw [actual_pauli_kernel_from_interaction U _ (oneQubitAction_hermitian _ pauliY_is_hermitian l)
    t ht k, localY_row_ground]
  by_cases hl : l = k
  · subst l
    rw [if_pos rfl, if_pos rfl, pauliResponseCoefficient]
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    split_ifs with hk
    · rw [hI, Complex.one_im, mul_zero]
    · rw [← mul_assoc, hI, one_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
  · have hne : qubitFlip k ≠ qubitFlip l := fun h ↦ hl (qubitFlip_injective h).symm
    rw [if_neg hl, if_neg hne, zero_mul, Complex.zero_im, mul_zero]

/-- The original five output matrices in the paper's order. -/
def fivePauliOutputs : Fin 5 → Matrix TripleQubit TripleQubit ℂ :=
  ![oneQubitAction pauliX 0, oneQubitAction pauliY 0, oneQubitAction pauliX 1,
    oneQubitAction pauliY 1, oneQubitAction pauliX 2]

def exactPauliKernels (k : Fin 3) (l : Fin 5) (t : ℝ) : ℝ :=
  (![![2 * Real.cos (2 * t), -2 * Real.sin (2 * t), 0, 0, 0],
     ![0, 0, 2 * Real.cos (2 * t), -2 * Real.sin (2 * t), 0],
     ![0, 0, 0, 0, 2] ] : Fin 3 → Fin 5 → ℝ) k l

/-- The five-output Pauli kernel used by the Gramian examples comes from the actual nominal flow. -/
theorem actual_five_pauli_kernels
    (U : FundamentalSolution (fun _ : ℝ ↦ Complex.I • threeQubitNominalDrift) 0 Real.pi)
    (t : ℝ) (ht : t ∈ Icc 0 Real.pi) (l : Fin 5) (k : Fin 3) :
    terminalKernel U qubitInitialState fivePauliOutputs (oneQubitAction pauliY) l k t =
      exactPauliKernels k l t := by
  fin_cases l
  · change terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliX 0)
      (oneQubitAction pauliY) () k t = _
    rw [actual_pauli_X_kernel U t ht]
    fin_cases k <;> norm_num [exactPauliKernels, Fin.ext_iff]
  · change terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliY 0)
      (oneQubitAction pauliY) () k t = _
    rw [actual_pauli_Y_kernel U t ht]
    fin_cases k <;> norm_num [exactPauliKernels, Fin.ext_iff]
  · change terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliX 1)
      (oneQubitAction pauliY) () k t = _
    rw [actual_pauli_X_kernel U t ht]
    fin_cases k <;> norm_num [exactPauliKernels, Matrix.cons_val_two, Fin.ext_iff]
  · change terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliY 1)
      (oneQubitAction pauliY) () k t = _
    rw [actual_pauli_Y_kernel U t ht]
    fin_cases k <;> norm_num [exactPauliKernels, Matrix.cons_val_three, Fin.ext_iff]
  · change terminalKernel U qubitInitialState (fun _ : Unit ↦ oneQubitAction pauliX 2)
      (oneQubitAction pauliY) () k t = _
    rw [actual_pauli_X_kernel U t ht]
    fin_cases k <;> norm_num [exactPauliKernels, Matrix.cons_val_four, Fin.ext_iff]

end

end QuantumOutputControl
