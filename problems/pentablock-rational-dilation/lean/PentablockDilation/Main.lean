import PentablockDilation.Contraction
import PentablockDilation.NoDilation

/-!
# Rational dilation fails on the pentablock
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace PentablockDilation

universe v w

theorem le_norm_star_apply {T : E3 →L[ℂ] E3} {e y : E3} {c : ℂ} (he : ‖e‖ = 1) (hy : ‖y‖ = 1)
    (h : T y = c • e) : ‖c‖ ≤ ‖star T e‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (star T e) y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, h,
    inner_smul_right, inner_self_eq_norm_sq_to_K, he, hy] at h1
  simpa [ContinuousLinearMap.star_eq_adjoint] using h1

theorem modelOp_single_one (c x y : ℂ) : modelOp c x y (EuclideanSpace.single 1 1) =
    !₂[x, c, 0] := by
  ext i
  rw [modelOp, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [model, Matrix.mulVec, dotProduct]

theorem modelOp_single_two (c x y : ℂ) : modelOp c x y (EuclideanSpace.single 2 1) =
    !₂[y, 0, c] := by
  ext i
  rw [modelOp, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [model, Matrix.mulVec, dotProduct]

theorem vec_eq_smul_single (c : ℂ) : (!₂[c, 0, 0] : E3) = c • EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp

/-- The triple has no dilation to a commuting normal triple with joint spectrum in the closed
pentablock: `A A* + S S* / 4 = 2 E₁₁`. -/
theorem not_hasDilationIn_triple : ¬ HasDilationIn.{0, v, w} (closure pentablock) triple := by
  intro h
  have hb := h.bound (EuclideanSpace.single 0 1)
  have hn : ∀ i : Fin 3, ‖(EuclideanSpace.single i 1 : E3)‖ = 1 := fun i => by simp
  have h0 : ‖(1 : ℂ)‖ ≤ ‖star (triple 0) (EuclideanSpace.single 0 1)‖ :=
    le_norm_star_apply (hn 0) (hn 1) ((modelOp_single_one 0 1 0).trans (vec_eq_smul_single 1))
  have h1 : ‖(2 : ℂ)‖ ≤ ‖star (triple 1) (EuclideanSpace.single 0 1)‖ :=
    le_norm_star_apply (hn 0) (hn 2) ((modelOp_single_two 0 0 2).trans (vec_eq_smul_single 2))
  rw [hn 0] at hb
  rw [norm_one] at h0
  rw [Complex.norm_ofNat] at h1
  nlinarith

/-- **The strongest form.** -/
theorem main_strong : StatementStrong.{v, w} :=
  ⟨triple, triple_commute, isRationalSpectralSet_triple, not_hasDilationIn_triple⟩

/-- **Rational dilation fails on the pentablock.** -/
theorem main : Statement.{v, w} := statement_of_strong main_strong

end PentablockDilation
