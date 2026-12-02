import WignerDilation.OperatorProofs.PencilGaussian
import WignerDilation.OperatorProofs.MatrixWordSum

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Kronecker

noncomputable section

variable {d k N : ℕ}

private theorem ofFn_prod_kronecker {p : ℕ}
    (X : Fin p → Matrix (Fin k) (Fin k) ℂ) (Y : Fin p → Matrix (Fin N) (Fin N) ℂ) :
    (List.ofFn fun i ↦ X i ⊗ₖ Y i).prod =
      (List.ofFn X).prod ⊗ₖ (List.ofFn Y).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, Matrix.mul_kronecker_mul]

/-- The exact weighted word expansion of every finite affine Gaussian pencil
trace moment. A zero-color slot is the deterministic coefficient times the
identity, so the associated random subword deletes precisely those slots. -/
theorem trace_gueAffinePencil_pow
    (C : Matrix (Fin k) (Fin k) ℂ) (A : Fin d → Matrix (Fin k) (Fin k) ℂ)
    (g : Fin d × (Fin N × Fin N) → ℝ) (p : ℕ) :
    let first : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ := fun j ↦ j.elim C A
    let second : Option (Fin d) → Matrix (Fin N) (Fin N) ℂ :=
      fun j ↦ j.elim 1 (fun i ↦ gueMatrix (fun q ↦ g (i, q)))
    Matrix.trace (gueAffinePencil C A g ^ p) = ∑ c : Fin p → Option (Fin d),
      Matrix.trace (List.ofFn fun j ↦ first (c j)).prod *
        Matrix.trace (List.ofFn fun j ↦ second (c j)).prod := by
  dsimp only
  let first : Option (Fin d) → Matrix (Fin k) (Fin k) ℂ := fun j ↦ j.elim C A
  let second : Option (Fin d) → Matrix (Fin N) (Fin N) ℂ :=
    fun j ↦ j.elim 1 (fun i ↦ gueMatrix (fun q ↦ g (i, q)))
  let B : Option (Fin d) → Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ :=
    fun i ↦ first i ⊗ₖ second i
  have h : gueAffinePencil C A g = ∑ i, B i := by
    simp [gueAffinePencil, Fintype.sum_option, B, first, second]
  rw [h, sum_pow_eq_sum_ofFn_prod, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  change Matrix.trace (List.ofFn fun j ↦ first (c j) ⊗ₖ second (c j)).prod =
    Matrix.trace (List.ofFn fun j ↦ first (c j)).prod *
      Matrix.trace (List.ofFn fun j ↦ second (c j)).prod
  rw [ofFn_prod_kronecker, Matrix.trace_kronecker]

end

end WignerDilation.OperatorProofs
