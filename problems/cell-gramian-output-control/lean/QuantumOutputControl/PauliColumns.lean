import QuantumOutputControl.PauliNominal
import QuantumOutputControl.EndpointDerivative

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix WithLp
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

def qubitGround : TripleQubit := ((0, 0), 0)

def qubitFlip : Fin 3 → TripleQubit := ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]

/-- An operator on the specified factor, with the computational order used in the note. -/
def oneQubitAction (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → Matrix TripleQubit TripleQubit ℂ :=
  ![(M ⊗ₖ 1) ⊗ₖ 1, (1 ⊗ₖ M) ⊗ₖ 1, (1 ⊗ₖ 1) ⊗ₖ M]

theorem qubitFlip_injective : Function.Injective qubitFlip := by decide

theorem localX_col_ground (i : TripleQubit) (k : Fin 3) :
    oneQubitAction pauliX k i qubitGround = if i = qubitFlip k then 1 else 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := i
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [oneQubitAction, qubitGround, qubitFlip, pauliX, Matrix.kronecker_apply,
      Matrix.one_apply]

theorem localY_col_ground (i : TripleQubit) (k : Fin 3) :
    oneQubitAction pauliY k i qubitGround = if i = qubitFlip k then Complex.I else 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := i
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [oneQubitAction, qubitGround, qubitFlip, pauliY, Matrix.kronecker_apply,
      Matrix.one_apply]

theorem localX_row_ground (i : TripleQubit) (k : Fin 3) :
    oneQubitAction pauliX k qubitGround i = if i = qubitFlip k then 1 else 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := i
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [oneQubitAction, qubitGround, qubitFlip, pauliX, Matrix.kronecker_apply,
      Matrix.one_apply]

theorem localY_row_ground (i : TripleQubit) (k : Fin 3) :
    oneQubitAction pauliY k qubitGround i = if i = qubitFlip k then -Complex.I else 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := i
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [oneQubitAction, qubitGround, qubitFlip, pauliY, Matrix.kronecker_apply,
      Matrix.one_apply]

theorem oneQubitAction_hermitian (M : Matrix (Fin 2) (Fin 2) ℂ) (h : Mᴴ = M) (k : Fin 3) :
    (oneQubitAction M k)ᴴ = oneQubitAction M k := by
  fin_cases k <;> simp [oneQubitAction, Matrix.conjTranspose_kronecker, h]

theorem pauliX_is_hermitian : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliY_is_hermitian : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

def interactionPauliY (t : ℝ) (k : Fin 3) : Matrix TripleQubit TripleQubit ℂ :=
  (diagonal (threeQubitPhase t))ᴴ * oneQubitAction pauliY k * diagonal (threeQubitPhase t)

theorem interactionPauliY_hermitian (t : ℝ) (k : Fin 3) :
    (interactionPauliY t k)ᴴ = interactionPauliY t k := by
  simp only [interactionPauliY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    oneQubitAction_hermitian pauliY pauliY_is_hermitian, Matrix.mul_assoc]

private theorem threeQubitPhase_ground (t : ℝ) :
    threeQubitPhase t qubitGround = Complex.exp ((-(2 * t) : ℝ) * Complex.I) := by
  simp only [threeQubitPhase, pauliDriftDiagonal, qubitGround, pauliBitSign, if_true,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

private theorem threeQubitPhase_flip (t : ℝ) (j : Fin 3) :
    threeQubitPhase t (qubitFlip j) = if j = 2 then threeQubitPhase t qubitGround else 1 := by
  fin_cases j <;> simp [threeQubitPhase, qubitFlip, qubitGround, pauliDriftDiagonal, pauliBitSign]

private theorem ground_phase_unit (t : ℝ) :
    star (threeQubitPhase t qubitGround) * threeQubitPhase t qubitGround = 1 := by
  rw [threeQubitPhase_ground, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show ((-(2 * t) : ℝ) : ℂ) * -Complex.I + ((-(2 * t) : ℝ) : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero]

def pauliResponseCoefficient (t : ℝ) (k : Fin 3) : ℂ :=
  if k = 2 then Complex.I else Complex.I * Complex.exp ((-(2 * t) : ℝ) * Complex.I)

/-- The physical interaction-picture control column, including the sign of the phase. -/
theorem interactionPauliY_col_ground (t : ℝ) (k : Fin 3) (i : TripleQubit) :
    interactionPauliY t k i qubitGround =
      if i = qubitFlip k then pauliResponseCoefficient t k else 0 := by
  rw [interactionPauliY, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, localY_col_ground]
  split_ifs with hi
  · subst i
    rw [threeQubitPhase_flip, pauliResponseCoefficient]
    by_cases hk : k = 2
    · rw [if_pos hk, if_pos hk]
      calc
        _ = Complex.I * (star (threeQubitPhase t qubitGround) *
          threeQubitPhase t qubitGround) := by ring
        _ = _ := by rw [ground_phase_unit, mul_one]
    · rw [if_neg hk, if_neg hk, star_one, one_mul, threeQubitPhase_ground]
  · rw [mul_zero, zero_mul]

end

end QuantumOutputControl
