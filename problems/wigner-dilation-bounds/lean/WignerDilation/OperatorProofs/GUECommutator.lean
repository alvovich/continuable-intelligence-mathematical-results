import WignerDilation.OperatorProofs.GUEBasisCovariance
import WignerDilation.OperatorProofs.FiniteKroneckerNorm

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {d k N : ℕ}

/-- The reversed product block in the bosonic Gaussian commutator. -/
def coefficientCommutator {I J : Type*} [Fintype J]
    (B : I → Matrix J J ℂ) (D : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  fun a b ↦ (B b.1 * D * B a.1) a.2 b.2

/-- The inner part of the complete Gaussian coefficient commutator for GUE. -/
def gueInnerCommutator (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin N) ((Fin N × Fin N) × Fin N) ℂ :=
  fun a b ↦ (gueCoeffMatrix b.1 * gueCoeffMatrix a.1) a.2 b.2

theorem gueInnerCommutator_hermitian (N : ℕ) : (gueInnerCommutator N).IsHermitian := by
  ext a b
  change ((gueCoeffMatrix a.1 * gueCoeffMatrix b.1)ᴴ) a.2 b.2 = _
  rw [Matrix.conjTranspose_mul, (gueCoeffMatrix_hermitian a.1).eq,
    (gueCoeffMatrix_hermitian b.1).eq]
  rfl

/-- The square of the exact inner commutator is a scalar identity. -/
theorem gueInnerCommutator_sq (hN : 0 < N) :
    gueInnerCommutator N * gueInnerCommutator N =
      ((N : ℂ)⁻¹) ^ 2 • (1 : Matrix ((Fin N × Fin N) × Fin N) ((Fin N × Fin N) × Fin N) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  change (∑ q : Fin N × Fin N, ∑ j : Fin N,
      (gueCoeffMatrix q * gueCoeffMatrix a.1) a.2 j *
        (gueCoeffMatrix b.1 * gueCoeffMatrix q) j b.2) =
    ((N : ℂ)⁻¹) ^ 2 * (1 : Matrix ((Fin N × Fin N) × Fin N) ((Fin N × Fin N) × Fin N) ℂ) a b
  have h (q : Fin N × Fin N) :
      (∑ j : Fin N, (gueCoeffMatrix q * gueCoeffMatrix a.1) a.2 j *
        (gueCoeffMatrix b.1 * gueCoeffMatrix q) j b.2) =
      (gueCoeffMatrix q * (gueCoeffMatrix a.1 * gueCoeffMatrix b.1) *
        gueCoeffMatrix q) a.2 b.2 := by
    rw [← Matrix.mul_apply]
    simp only [mul_assoc]
  simp_rw [h, ← Matrix.sum_apply, sum_gueCoeffMatrix_mul_mul, trace_gueCoeffMatrix_mul hN]
  rcases a with ⟨p, i⟩
  rcases b with ⟨r, j⟩
  by_cases hpr : p = r <;> by_cases hij : i = j <;>
    simp [hpr, hij, Matrix.one_apply, pow_two]

/-- The operator norm of the GUE inner commutator is exactly (1/N). -/
theorem norm_gueInnerCommutator (hN : 0 < N) :
    ‖gueInnerCommutator N‖ = (N : ℝ)⁻¹ := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hSelf : IsSelfAdjoint (gueInnerCommutator N) :=
    (gueInnerCommutator_hermitian N).isSelfAdjoint
  have h := hSelf.norm_mul_self
  rw [gueInnerCommutator_sq hN, norm_smul, norm_pow, norm_inv, Complex.norm_natCast,
    norm_one, mul_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h.symm

/-- Separate the fixed coefficient indices from the two GUE coordinate indices. -/
def pencilCommutatorReindex (d k N : ℕ) :
    ((Fin d × (Fin N × Fin N)) × (Fin k × Fin N)) ≃
      ((Fin d × Fin k) × ((Fin N × Fin N) × Fin N)) where
  toFun a := ((a.1.1, a.2.1), (a.1.2, a.2.2))
  invFun a := ((a.1.1, a.2.1), (a.1.2, a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The literal weighted CCR block splits into a fixed finite block and the exact
normalized GUE factor. The ordering agrees with the transposed coefficient block
in the bosonic commutation identity. -/
theorem guePencilCommutator_reindex
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
    let e := (pencilCommutatorReindex d k N).symm
    (coefficientCommutator (guePencilCoefficient (N := N) A)
        (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))).submatrix e e =
      coefficientCommutator A D ⊗ₖ gueInnerCommutator N := by
  dsimp only
  ext a b
  change ((A b.1.1 ⊗ₖ gueCoeffMatrix b.2.1) * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
        (A a.1.1 ⊗ₖ gueCoeffMatrix a.2.1)) (a.1.2, a.2.2) (b.1.2, b.2.2) =
      (A b.1.1 * D * A a.1.1) a.1.2 b.1.2 *
        (gueCoeffMatrix b.2.1 * gueCoeffMatrix a.2.1) a.2.2 b.2.2
  rw [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.mul_kronecker_mul]
  rfl

/-- Concrete (O(1/N)) operator norm bound for the actual structured bosonic
commutator of the affine GUE pencil, for every fixed weighted test (D). -/
theorem norm_guePencilCommutator_le (hN : 0 < N)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
    ‖coefficientCommutator (guePencilCoefficient (N := N) A)
      (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))‖ ≤
      ‖coefficientCommutator A D‖ * (N : ℝ)⁻¹ := by
  rw [← norm_reindex_square_eq (pencilCommutatorReindex d k N), guePencilCommutator_reindex]
  exact (norm_kronecker_le_mul _ _).trans_eq
    (congrArg (fun x : ℝ ↦ ‖coefficientCommutator A D‖ * x) (norm_gueInnerCommutator hN))

private theorem sum_gueCoeffMatrix_sq (hN : 0 < N) :
    (∑ p : Fin N × Fin N, gueCoeffMatrix p * gueCoeffMatrix p) = 1 := by
  have h := sum_gueCoeffMatrix_mul_mul (1 : Matrix (Fin N) (Fin N) ℂ)
  have hC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa only [mul_one, Matrix.trace_one, Fintype.card_fin,
    inv_mul_cancel₀ hC, one_smul] using h

/-- Lifting a fixed weight by the identity leaves the weighted covariance action
of the actual Gaussian coefficients equal to the original free pencil covariance. -/
theorem sum_guePencilCoefficient_weight_mul (hN : 0 < N)
    (A : Fin d → Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
    (∑ q : Fin d × (Fin N × Fin N),
      guePencilCoefficient A q * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
        guePencilCoefficient A q) =
      (∑ i, A i * D * A i) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hh (i : Fin d) (p : Fin N × Fin N) :
      guePencilCoefficient A (i, p) * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
          guePencilCoefficient A (i, p) =
        (A i * D * A i) ⊗ₖ (gueCoeffMatrix p * gueCoeffMatrix p) := by
    change ((A i ⊗ₖ gueCoeffMatrix p) * (D ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))) *
      (A i ⊗ₖ gueCoeffMatrix p) = _
    rw [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hh]
  ext a b
  simp only [Matrix.sum_apply]
  change (∑ i, ∑ p : Fin N × Fin N,
    (A i * D * A i) a.1 b.1 * (gueCoeffMatrix p * gueCoeffMatrix p) a.2 b.2) =
    (∑ i, A i * D * A i) a.1 b.1 * (1 : Matrix (Fin N) (Fin N) ℂ) a.2 b.2
  rw [Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Matrix.sum_apply, sum_gueCoeffMatrix_sq hN]

end

end WignerDilation.OperatorProofs
