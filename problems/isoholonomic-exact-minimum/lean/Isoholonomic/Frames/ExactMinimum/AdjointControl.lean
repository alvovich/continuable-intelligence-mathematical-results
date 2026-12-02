import Isoholonomic.Frames.ExactMinimum.ControlPath
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! The adjoint equation and block projections for horizontal controls. -/

namespace Isoholonomic.AdjointControl

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius

/-- Conjugation of a fixed ambient covector gives the body adjoint equation. -/
theorem adjoint_hasDerivAt {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [NormedStarGroup R]
    {Q : ℝ → R} {t : ℝ} {u : R} (z : R) (hQ : HasDerivAt Q (Q t * u) t)
    (hu : star u = -u) :
    HasDerivAt (fun s => star (Q s) * z * Q s)
      (star (Q t) * z * Q t * u - u * (star (Q t) * z * Q t)) t := by
  have hd := (hQ.star.mul_const z).mul hQ
  have heq : star (Q t * u) * z * Q t + star (Q t) * z * (Q t * u) =
      star (Q t) * z * Q t * u - u * (star (Q t) * z * Q t) := by
    rw [star_mul, hu, neg_mul, neg_mul, neg_mul, sub_eq_add_neg, add_comm]
    simp only [mul_assoc]
  rw [heq] at hd
  exact hd

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

abbrev Carrier (κ ν : Type*) := Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ

/-- The diagonal blocks of a body matrix. -/
def vertical (H : Carrier κ ν) : Carrier κ ν :=
  Matrix.fromBlocks H.toBlocks₁₁ 0 0 H.toBlocks₂₂

/-- The off-diagonal blocks of a body matrix. -/
def horizontal (H : Carrier κ ν) : Carrier κ ν :=
  Matrix.fromBlocks 0 H.toBlocks₁₂ H.toBlocks₂₁ 0

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
theorem split_blocks (H : Carrier κ ν) : vertical H + horizontal H = H := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [vertical, horizontal, Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- The diagonal-block projection as a bounded real-linear map. -/
noncomputable def verticalCLM : Carrier κ ν →L[ℝ] Carrier κ ν :=
  (show Carrier κ ν →ₗ[ℝ] Carrier κ ν from
    { toFun := vertical
      map_add' := fun A B => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [vertical, Matrix.toBlocks₁₁,
          Matrix.toBlocks₂₂]
      map_smul' := fun r A => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [vertical, Matrix.toBlocks₁₁,
          Matrix.toBlocks₂₂] }).toContinuousLinearMap

omit [DecidableEq κ] [DecidableEq ν] in
/-- A commutator between a vertical matrix and a horizontal matrix
has zero diagonal blocks. -/
theorem vertical_commutator_vanishes (K U : Carrier κ ν) :
    vertical (vertical K * horizontal U - horizontal U * vertical K) = 0 := by
  simp only [vertical, horizontal, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]


/-- A bounded linear map preserves absolute continuity of a path. -/
private theorem ac_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {a b : ℝ} {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => L (f t)) a b := by
  apply Isoholonomic.ControlPath.ac_of_dist_le (hf.const_smul ‖L‖)
  intro x _ y _
  rw [dist_smul₀, Real.norm_of_nonneg (norm_nonneg L), dist_eq_norm, dist_eq_norm,
    ← map_sub]
  exact L.le_opNorm _

/-- The vertical part of an adjoint covector is constant whenever the
off-diagonal part equals a fixed scalar multiple of the horizontal control. -/
theorem vertical_constant {Λ u : ℝ → Carrier κ ν} {a b c : ℝ}
    (hAC : AbsolutelyContinuousOnInterval Λ a b)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt Λ (Λ t * u t - u t * Λ t) t)
    (hP : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      horizontal (Λ t) = c • u t ∧ horizontal (u t) = u t) :
    ∀ t ∈ uIcc a b, vertical (Λ t) = vertical (Λ a) := by
  have hAC' := ac_clm (verticalCLM (κ := κ) (ν := ν)) hAC
  have hD' : ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt (fun s => verticalCLM (Λ s)) 0 t := by
    filter_upwards [hD, hP] with t htD htP ht
    obtain ⟨hΛ, hu⟩ := htP ht
    have hCom : Λ t * u t - u t * Λ t =
        vertical (Λ t) * horizontal (u t) - horizontal (u t) * vertical (Λ t) := by
      rw [hu]
      have hsum := split_blocks (Λ t)
      conv_lhs => rw [← hsum, hΛ]
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      abel
    have hv : verticalCLM (Λ t * u t - u t * Λ t) = 0 := by
      change vertical (Λ t * u t - u t * Λ t) = 0
      rw [hCom, vertical_commutator_vanishes]
    have hd := (verticalCLM (κ := κ) (ν := ν)).hasFDerivAt.comp_hasDerivAt t (htD ht)
    exact hd.congr_deriv hv
  obtain ⟨K, hK⟩ := hAC'.const_of_ae_hasDerivAt_zero hD'
  intro t ht
  exact (hK t ht).trans (hK a left_mem_uIcc).symm

end Isoholonomic.AdjointControl

#print axioms Isoholonomic.AdjointControl.adjoint_hasDerivAt
#print axioms Isoholonomic.AdjointControl.vertical_commutator_vanishes

#print axioms Isoholonomic.AdjointControl.vertical_constant
