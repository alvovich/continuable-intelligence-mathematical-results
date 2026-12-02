import AdiabaticPositivity.ResetEvolution
import AdiabaticPositivity.Dephasing

/-! # Actual qubit Schur maps for the dispersive reduction -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- Entrywise multiplier acting on the actual matrix algebra. -/
def qubitSchur (W : Qubit) : Qubit →ₗ[ℂ] Qubit where
  toFun X := Matrix.of fun i j => W i j * X i j
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add]
  map_smul' r X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem qubitSchur_apply (W X : Qubit) (i j : Fin 2) :
    qubitSchur W X i j = W i j * X i j := rfl

private def diagonalEmbedding : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i a => if i.1 = a ∧ i.2 = a then 1 else 0

theorem choi_qubitSchur (W : Qubit) :
    choi (qubitSchur W) = diagonalEmbedding * W * diagonalEmbeddingᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    simp [choi, diagonalEmbedding, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitSchur_cp (W : Qubit) (hW : W.PosSemidef) : MatrixCP (qubitSchur W) := by
  rw [matrixCP_iff_choi, choi_qubitSchur]
  exact hW.mul_mul_conjTranspose_same _

/-- Matrix of symbol values for a Hermitian coherence multiplier. -/
def coherenceSymbol (z : ℂ) : Qubit := !![1, z; star z, 1]

noncomputable def dephasingSymbol (t sgn : ℝ) : Qubit :=
  coherenceSymbol ((1 - 3 * t ^ 2 : ℝ) + (sgn * (2 * t) : ℝ) * Complex.I)

/-- The injection block with signed fast Hamiltonian. -/
noncomputable def dephasingInjectionBlock (t sgn : ℝ) : Qubit →ₗ[ℂ] Qubit :=
  (1 / 2 : ℝ) • qubitSchur (dephasingSymbol t sgn)

theorem dephasingInjectionBlock_cp {t : ℝ} (ht : 0 ≤ t) (hthird : t ≤ 1 / 3)
    (sgn : ℝ) (hs : sgn ^ 2 = 1) : MatrixCP (dephasingInjectionBlock t sgn) :=
  (qubitSchur_cp _ (dephasing_coherence_psd ht hthird sgn hs)).real_smul _ (by norm_num)

theorem dephasingInjectionBlock_trace (t sgn : ℝ) (X : Qubit) :
    (dephasingInjectionBlock t sgn X).trace = (1 / 2 : ℝ) • X.trace := by
  simp [dephasingInjectionBlock, dephasingSymbol, coherenceSymbol, Matrix.trace_smul,
    Matrix.trace_fin_two, smul_add]

/-- The actual Pauli matrix used in the diagonal fast blocks. -/
def pauliZ : Qubit := !![1, 0; 0, -1]

private def pauliDiag (i : Fin 2) : ℂ := if i = 0 then 1 else -1

private theorem pauliZ_diagonal : pauliZ = Matrix.diagonal pauliDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliDiag]

/-- The projection onto off-diagonal entries. -/
def coherenceProjection : Qubit →ₗ[ℂ] Qubit := qubitSchur !![0, 1; 1, 0]

/-- The actual commutator appearing from the Hamiltonian coupling. -/
def dispersiveT : Qubit →ₗ[ℂ] Qubit := qubitSchur !![0, -2 * Complex.I; 2 * Complex.I, 0]

theorem coherenceProjection_adZ :
    coherenceProjection =
      (1 / 2 : ℂ) • (LinearMap.id - sandwich pauliZ pauliZ) := by
  apply LinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coherenceProjection, pauliZ_diagonal, pauliDiag,
      Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring

theorem dispersiveT_commutator (X : Qubit) :
    dispersiveT X = -Complex.I • (pauliZ * X - X * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersiveT, pauliZ_diagonal, pauliDiag,
      Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring

theorem coherenceProjection_comp :
    coherenceProjection.comp coherenceProjection = coherenceProjection := by
  apply LinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coherenceProjection]

theorem coherenceProjection_trace (X : Qubit) : (coherenceProjection X).trace = 0 := by
  simp [coherenceProjection, Matrix.trace_fin_two]

/-- Polynomial maps for the sum, difference and reduced generator. -/
noncomputable def dispersiveS (t : ℝ) : Qubit →ₗ[ℂ] Qubit :=
  LinearMap.id - (3 * t ^ 2) • coherenceProjection

noncomputable def dispersiveY (t : ℝ) : Qubit →ₗ[ℂ] Qubit := t • dispersiveT

noncomputable def dispersiveG (t : ℝ) : Qubit →ₗ[ℂ] Qubit :=
  (-4 * t ^ 2) • coherenceProjection

theorem dispersiveG_jump (t : ℝ) :
    dispersiveG t = (2 * t ^ 2) • (sandwich pauliZ pauliZ - LinearMap.id) := by
  have he (U : Qubit →ₗ[ℂ] Qubit) : (1 / 2 : ℂ) • U = (1 / 2 : ℝ) • U := by
    apply LinearMap.ext
    intro X
    ext i j
    change (1 / 2 : ℂ) * U X i j = (1 / 2 : ℝ) • U X i j
    norm_num [Complex.real_smul]
  rw [dispersiveG, coherenceProjection_adZ, he]
  module

theorem dispersiveInjectionBlock_eq_first (t : ℝ) :
    dephasingInjectionBlock t (-1) = (1 / 2 : ℝ) • (dispersiveS t + dispersiveY t) := by
  apply LinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dephasingInjectionBlock, dephasingSymbol, coherenceSymbol, dispersiveS, dispersiveY,
      coherenceProjection, dispersiveT, Complex.real_smul, Matrix.add_apply, Matrix.sub_apply] <;>
    ring

theorem dispersiveInjectionBlock_eq_second (t : ℝ) :
    dephasingInjectionBlock t 1 = (1 / 2 : ℝ) • (dispersiveS t - dispersiveY t) := by
  apply LinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dephasingInjectionBlock, dephasingSymbol, coherenceSymbol, dispersiveS, dispersiveY,
      coherenceProjection, dispersiveT, Complex.real_smul, Matrix.sub_apply] <;>
    ring

end AdiabaticPositivity
