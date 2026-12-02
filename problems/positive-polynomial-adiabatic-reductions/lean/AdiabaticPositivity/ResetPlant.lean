import AdiabaticPositivity.ChoiCriterion
import Mathlib.LinearAlgebra.Eigenspace.Basic
import AdiabaticPositivity.Reset

/-! # The literal reset plant and its fixed spectral gap -/

namespace AdiabaticPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem choi_reset_arbitrary (σ : Matrix n n ℂ) :
    choi (resetMap σ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) =
      (1 : Matrix m m ℂ) ⊗ₖ σ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a = b <;> simp [choi, resetMap, hab]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem resetMap_cp [Finite n] (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) :
    MatrixCP (resetMap σ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  classical
  let := Fintype.ofFinite n
  rw [matrixCP_iff_choi, choi_reset_arbitrary]
  exact Matrix.PosSemidef.one.kronecker hσ

/-- The actual unit-rate reset generator on a matrix summand. -/
def resetPlant (σ : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  resetMap σ - LinearMap.id

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem resetPlant_apply (σ X : Matrix n n ℂ) :
    resetPlant σ X = X.trace • σ - X := rfl

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem resetPlant_trace (σ : Matrix n n ℂ) (hσ : σ.trace = 1) (X : Matrix n n ℂ) :
    (resetPlant σ X).trace = 0 := by simp [resetPlant_apply, hσ]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem resetPlant_zero (σ : Matrix n n ℂ) (hσ : σ.trace = 1) : resetPlant σ σ = 0 := by
  simp [resetPlant_apply, hσ]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem resetPlant_traceless (σ X : Matrix n n ℂ) (hX : X.trace = 0) :
    resetPlant σ X = -X := by simp [resetPlant_apply, hX]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem resetPlant_eigenvalue (σ X : Matrix n n ℂ) (hσ : σ.trace = 1)
    (hX : X ≠ 0) (z : ℂ) (hEig : resetPlant σ X = z • X) : z = 0 ∨ z = -1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have hTrace := congrArg Matrix.trace hEig
    rw [resetPlant_trace σ hσ, Matrix.trace_smul, smul_eq_mul] at hTrace
    have hTrX := (mul_eq_zero.mp hTrace.symm).resolve_left hz
    rw [resetPlant_traceless σ X hTrX] at hEig
    have hEq : (z + 1) • X = 0 := by
      rw [add_smul, one_smul, ← hEig, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hEq).resolve_right hX)

/-- On the two-level plant both eigenvalues occur and there are no others. -/
theorem resetPlant_fixed_gap (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.trace = 1)
    (z : ℂ) :
    (∃ X : Matrix (Fin 2) (Fin 2) ℂ, X ≠ 0 ∧ resetPlant σ X = z • X) ↔ z = 0 ∨ z = -1 := by
  constructor
  · rintro ⟨X, hX, hEig⟩
    exact resetPlant_eigenvalue σ X hσ hX z hEig
  · rintro (rfl | rfl)
    · have hne : σ ≠ 0 := by
        intro he
        rw [he, Matrix.trace_zero] at hσ
        exact zero_ne_one hσ
      exact ⟨σ, hne, by simpa using resetPlant_zero σ hσ⟩
    · let X := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
      have hn : X ≠ 0 := by
        intro he
        have hh := congrFun (congrFun he (0 : Fin 2)) (1 : Fin 2)
        simp [X] at hh
      exact ⟨X, hn, by simpa using resetPlant_traceless σ X (by simp [X])⟩

/-- The only spectral values of the actual fixed-gap plant. -/
theorem resetPlant_spectrum (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.trace = 1) :
    spectrum ℂ (resetPlant σ) = {0, -1} := by
  ext z
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rw [← resetPlant_fixed_gap σ hσ z]
  constructor
  · rintro ⟨X, hX, hn⟩
    exact ⟨X, hn, hX⟩
  · rintro ⟨X, hn, hX⟩
    exact ⟨X, hX, hn⟩

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Exact factorization through the scalar slow algebra and its trace reduction. -/
theorem resetPlant_scalar_reduction (σ : Matrix n n ℂ) (hσ : σ.trace = 1) :
    let J : ℂ →ₗ[ℂ] Matrix n n ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight σ
    let R := Matrix.traceLinearMap n ℂ ℂ
    (resetPlant σ).comp J = 0 ∧ R.comp J = LinearMap.id ∧ J.comp R = resetMap σ := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro z
    change resetPlant σ (z • σ) = 0
    simp [map_smul, resetPlant_zero σ hσ]
  · apply LinearMap.ext
    intro z
    change (z • σ).trace = z
    simp [hσ]
  · rfl

end AdiabaticPositivity
