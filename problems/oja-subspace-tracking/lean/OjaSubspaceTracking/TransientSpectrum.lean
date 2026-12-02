import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spectrum of the constant nonnormal example

For `A = diag(1, B)` with `B = [[0, M], [0, -1]]`, the frame
`Ψ = [[1, 0, 0], [0, 1, -M], [0, 0, 1]]` gives `A Ψ = Ψ diag(1, 0, -1)` with `det Ψ = 1`.
The characteristic determinant is `(λ - 1) λ (λ + 1)`, so the three eigenvalues `1, 0, -1`
are distinct, and with `r = 1` the gap `min_i (1 - λ⁻ᵢ)` over `λ⁻ ∈ {0, -1}` equals one.
The transient growth of the example uses `M > 3`; the spectral statements hold for every `M`.
-/

namespace OjaSubspaceTracking

open Matrix

/-- The generator `diag(1, B)` with `B = [[0, M], [0, -1]]`. -/
def transientGenerator (M : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, M; 0, 0, -1]

/-- Eigenframe of `transientGenerator M`, leading column first. -/
def transientFrame (M : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, -M; 0, 0, 1]

/-- Eigenvalues in the frame order: the leading one, then the two trailing ones. -/
def transientEigenvalues : Fin 3 → ℝ := ![1, 0, -1]

/-- The trailing eigenvalues `λ⁻ = (0, -1)`. -/
def transientTrailing : Fin 2 → ℝ := ![0, -1]

theorem transientFrame_det (M : ℝ) : (transientFrame M).det = 1 := by
  simp [transientFrame, Matrix.det_fin_three]

theorem transient_frame_diagonalizes (M : ℝ) :
    transientGenerator M * transientFrame M =
      transientFrame M * diagonal transientEigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transientGenerator, transientFrame, transientEigenvalues, Matrix.mul_apply,
      Fin.sum_univ_three]

theorem transient_charDet (M μ : ℝ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - transientGenerator M).det = (μ - 1) * μ * (μ + 1) := by
  simp [transientGenerator, Matrix.det_fin_three]

/-- The real eigenvalues of `transientGenerator M` are exactly `1, 0, -1`. -/
theorem transient_eigenvalue_iff (M μ : ℝ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - transientGenerator M).det = 0 ↔
      μ = 1 ∨ μ = 0 ∨ μ = -1 := by
  rw [transient_charDet]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

theorem transientEigenvalues_injective : Function.Injective transientEigenvalues := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [transientEigenvalues]

/-- With `r = 1` the gap is one: `1 - λ⁻ᵢ ≥ 1` for both trailing eigenvalues, with equality
at `λ⁻ = 0`. -/
theorem transient_gap_eq_one :
    (∀ i, 1 ≤ transientEigenvalues 0 - transientTrailing i) ∧
      ∃ i, transientEigenvalues 0 - transientTrailing i = 1 := by
  refine ⟨fun i => ?_, ⟨0, by norm_num [transientEigenvalues, transientTrailing]⟩⟩
  fin_cases i <;> norm_num [transientEigenvalues, transientTrailing]

/-- The trailing eigenvalues are the last two diagonal entries of the frame order. -/
theorem transientTrailing_eq : transientTrailing = fun i => transientEigenvalues i.succ := by
  funext i
  fin_cases i <;> rfl

end OjaSubspaceTracking
