import WignerDilation.OperatorProofs.PencilGaussian

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem conjTranspose_kronecker_exact (A : Matrix L L ℂ) (B : Matrix R R ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext a b
  change star (A b.1 a.1 * B b.2 a.2) = star (A b.1 a.1) * star (B b.2 a.2)
  rw [star_mul, mul_comm]

private def kroneckerRightIdStarHom : Matrix L L ℂ →⋆ₙₐ[ℂ]
    Matrix (L × R) (L × R) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix R R ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_smul' c A := Matrix.smul_kronecker c A _
  map_star' A := by
    change Aᴴ ⊗ₖ (1 : Matrix R R ℂ) = (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ
    rw [conjTranspose_kronecker_exact, Matrix.conjTranspose_one]

private def kroneckerLeftIdStarHom : Matrix R R ℂ →⋆ₙₐ[ℂ]
    Matrix (L × R) (L × R) ℂ where
  toFun B := (1 : Matrix L L ℂ) ⊗ₖ B
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_smul' c A := Matrix.kronecker_smul c _ A
  map_star' B := by
    change (1 : Matrix L L ℂ) ⊗ₖ Bᴴ = ((1 : Matrix L L ℂ) ⊗ₖ B)ᴴ
    rw [conjTranspose_kronecker_exact, Matrix.conjTranspose_one]

/-- The finite Kronecker product is bounded by the product of the true
Hilbert operator norms. The two tensor embeddings are contractive star homomorphisms. -/
theorem norm_kronecker_le_mul (A : Matrix L L ℂ) (B : Matrix R R ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  let φ := kroneckerRightIdStarHom (L := L) (R := R)
  let ψ := kroneckerLeftIdStarHom (L := L) (R := R)
  have hA : ‖φ A‖ ≤ ‖A‖ := NonUnitalStarAlgHom.norm_apply_le φ A
  have hB : ‖ψ B‖ ≤ ‖B‖ := NonUnitalStarAlgHom.norm_apply_le ψ B
  have he : φ A * ψ B = A ⊗ₖ B := by
    change A ⊗ₖ (1 : Matrix R R ℂ) * ((1 : Matrix L L ℂ) ⊗ₖ B) = _
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rw [← he]
  exact (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) (norm_nonneg _))

/-- Reindexing the simultaneous row and column basis preserves the true
Hilbert operator norm. -/
theorem norm_reindex_square_eq (e : L ≃ R) (A : Matrix L L ℂ) :
    ‖A.submatrix e.symm e.symm‖ = ‖A‖ := by
  let φ : Matrix L L ℂ ≃⋆ₐ[ℂ] Matrix R R ℂ :=
    { __ := Matrix.reindexAlgEquiv ℂ ℂ e
      map_star' := fun _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact StarAlgEquiv.norm_map φ A

end

end WignerDilation.OperatorProofs
