import WignerDilation.OperatorProofs.GUEPolarization

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The column operator whose block rows are the Hermitian coordinate matrices. -/
def columnStack {ι n : Type*} (X : ι → Matrix n n ℂ) : Matrix (ι × n) n ℂ :=
  fun a b ↦ X a.1 a.2 b

theorem conjTranspose_columnStack_mul_self {ι n : Type*} [Fintype ι] [Fintype n]
    (X : ι → Matrix n n ℂ) :
    (columnStack X)ᴴ * columnStack X = ∑ i, (X i)ᴴ * X i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnStack, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]

theorem columnStack_norm_of_hermitian {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (X : ι → Matrix n n ℂ) (hX : ∀ i, (X i).IsHermitian) :
    ‖columnStack X‖ = Real.sqrt ‖∑ i, X i * X i‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (columnStack X)
  rw [conjTranspose_columnStack_mul_self] at h
  simp only [fun i ↦ (hX i).eq] at h
  rw [h, ← pow_two, Real.sqrt_sq (norm_nonneg _)]

/-- The exact operator whose norm is required in the GUE upper endpoint. -/
noncomputable def gueColumn {ι : Type*} {N : ℕ} (g : ι → Fin N × Fin N → ℝ) :
    Matrix (ι × Fin N) (Fin N) ℂ :=
  columnStack (fun i ↦ gueMatrix (g i))

theorem gueColumn_norm {ι : Type*} [Fintype ι] {N : ℕ} (g : ι → Fin N × Fin N → ℝ) :
    ‖gueColumn g‖ = Real.sqrt ‖∑ i, gueMatrix (g i) * gueMatrix (g i)‖ :=
  columnStack_norm_of_hermitian _ (fun _ ↦ gueMatrix_isHermitian _)

end WignerDilation.OperatorProofs
