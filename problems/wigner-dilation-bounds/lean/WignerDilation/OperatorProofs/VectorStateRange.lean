import WignerDilation.OperatorProofs.MatrixCubeRange
import Mathlib.Analysis.InnerProductSpace.GramMatrix

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual vector functional on the bounded operators. -/
noncomputable def vectorFunctional (v : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun T := ⟪v, T v⟫_ℂ
  map_add' T S := by simp
  map_smul' r T := by simp

private theorem matrix_vectorFunctional_star_mul (v : H) {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    Matrix.of (fun i j ↦ vectorFunctional v ((star M * M) i j)) =
      ∑ l, Matrix.gram ℂ (fun i ↦ M l i v) := by
  ext i j
  change ⟪v, (∑ l, star (M l i) * M l j) v⟫_ℂ = _
  simp only [sum_apply, inner_sum, Matrix.sum_apply, Matrix.gram, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  change ⟪v, (M l i).adjoint (M l j v)⟫_ℂ = _
  rw [adjoint_inner_right]

/-- The matrix of vector evaluations of a positive operator matrix is PSD. -/
theorem matrix_vectorFunctional_pos (v : H) {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)} (hM : 0 ≤ M) :
    (Matrix.of (fun i j ↦ vectorFunctional v (M i j))).PosSemidef := by
  refine AddSubmonoid.closure_induction
    (motive := fun D _ ↦ (Matrix.of (fun i j ↦ vectorFunctional v (D i j))).PosSemidef)
    ?_ ?_ ?_ (StarOrderedRing.nonneg_iff.mp hM)
  · rintro _ ⟨R, rfl⟩
    rw [matrix_vectorFunctional_star_mul]
    exact Matrix.posSemidef_sum _ (fun l _ ↦ Matrix.posSemidef_gram ℂ (fun i ↦ R l i v))
  · have h : Matrix.of (fun i j : Fin k ↦ vectorFunctional v
          ((0 : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) i j)) = 0 := by
      ext i j
      simp
    simpa only [h] using (Matrix.PosSemidef.zero (n := Fin k) (R := ℂ))
  · intro R S _ _ hr hs
    have h : Matrix.of (fun i j ↦ vectorFunctional v ((R + S) i j)) =
        Matrix.of (fun i j ↦ vectorFunctional v (R i j)) +
          Matrix.of (fun i j ↦ vectorFunctional v (S i j)) := by ext; simp
    rw [h]
    exact hr.add hs

/-- A unit vector yields a UCP map at every level by scalar evaluation times identity. -/
noncomputable def generatedVectorStateUCP (Y : ι → H →L[ℂ] H) (n : ℕ)
    (v : H) (hv : ‖v‖ = 1) : GeneratedUCP Y n where
  toLinearMap :=
    (LinearMap.toSpanSingleton ℂ (Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ)).comp
      ((vectorFunctional v).comp (generatedCStar Y).subtype.toAlgHom.toLinearMap)
  unital := by
    change ⟪v, v⟫_ℂ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  map_matrix_nonneg k M hM := by
    apply scalarTensor_nonneg
      (matrix_vectorFunctional_pos v hM) (zero_le_one (α := Matrix (Fin n) (Fin n) ℂ))

variable {d : ℕ}

/-- The exact zero tuple is realized at every level of the Fock matrix range. -/
theorem zero_mem_semicircular_generatedMatrixRange (n : ℕ) :
    (0 : Fin d → Matrix (Fin n) (Fin n) ℂ) ∈
      generatedMatrixRange (fun i : Fin d ↦ (2 : ℝ)⁻¹ • semicircular i) n := by
  let v : WordFock (Fin d) := vacuumVector
  refine ⟨generatedVectorStateUCP _ n v norm_vacuumVector, ?_⟩
  intro i
  change ⟪v, ((2 : ℝ)⁻¹ • semicircular i) v⟫_ℂ •
    (1 : Matrix (Fin n) (Fin n) ℂ) = 0
  have ha : (creation i).adjoint v = 0 := creation_adjoint_vacuum i
  have hc : ⟪v, creation i v⟫_ℂ = 0 := by
    change ⟪lp.single 2 [] (1 : ℂ), creation i v⟫_ℂ = 0
    rw [lp.inner_single_left, creation_apply]
    exact inner_zero_right _
  simp only [smul_apply, inner_smul_right_eq_smul, semicircular, add_apply, star_eq_adjoint,
    ha, add_zero, hc, smul_zero]
  exact zero_smul ℂ _

end WignerDilation.OperatorProofs
