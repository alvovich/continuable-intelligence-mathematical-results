import Isoholonomic.LinearAlgebra.SpectralApproximation
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Literal stochastic transition coefficients of unitary changes of basis -/
noncomputable section
namespace Isoholonomic.LinearAlgebra.UnitaryTransition
open scoped BigOperators InnerProductSpace
variable {𝕜 H I A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype I] [Fintype A]

def transition (b : OrthonormalBasis I 𝕜 H) (U : H ≃ₗᵢ[𝕜] H) (i j : I) : ℝ :=
  ‖inner 𝕜 (b i) (U (b j))‖ ^ 2

theorem transition_nonneg (b : OrthonormalBasis I 𝕜 H) (U : H ≃ₗᵢ[𝕜] H) (i j : I) :
    0 ≤ transition b U i j := sq_nonneg _

theorem transition_inverse (b : OrthonormalBasis I 𝕜 H) (U : H ≃ₗᵢ[𝕜] H) (i j : I) :
    transition b U.symm i j = transition b U j i := by
  rw [transition, transition, ← U.inner_map_eq_flip]
  rw [norm_inner_symm]

theorem transition_column (b : OrthonormalBasis I 𝕜 H) (U : H ≃ₗᵢ[𝕜] H) (j : I) :
    ∑ i, transition b U i j = 1 := by
  simp only [transition, b.sum_sq_norm_inner_right, U.norm_map, b.norm_eq_one, one_pow]

theorem transition_row (b : OrthonormalBasis I 𝕜 H) (U : H ≃ₗᵢ[𝕜] H) (i : I) :
    ∑ j, transition b U i j = 1 := by
  simpa only [transition_inverse] using transition_column b U.symm i

/-- The direct/inverse average; all coefficients are actual matrix entries. -/
def reversible (b : OrthonormalBasis I 𝕜 H) (U : A → H ≃ₗᵢ[𝕜] H) (i j : I) : ℝ :=
  (2 * Fintype.card A : ℝ)⁻¹ *
    ∑ a, (transition b (U a) i j + transition b (U a).symm i j)

theorem reversible_symmetric (b : OrthonormalBasis I 𝕜 H) (U : A → H ≃ₗᵢ[𝕜] H) (i j : I) :
    reversible b U i j = reversible b U j i := by
  simp only [reversible, transition_inverse]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem reversible_nonneg (b : OrthonormalBasis I 𝕜 H) (U : A → H ≃ₗᵢ[𝕜] H) (i j : I) :
    0 ≤ reversible b U i j := by
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun a _ => add_nonneg (transition_nonneg _ _ _ _)
      (transition_nonneg _ _ _ _))

theorem reversible_row [Nonempty A] (b : OrthonormalBasis I 𝕜 H)
    (U : A → H ≃ₗᵢ[𝕜] H) (i : I) : ∑ j, reversible b U i j = 1 := by
  simp only [reversible, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, transition_row, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  field_simp
  ring

theorem reversible_column [Nonempty A] (b : OrthonormalBasis I 𝕜 H)
    (U : A → H ≃ₗᵢ[𝕜] H) (j : I) : ∑ i, reversible b U i j = 1 := by
  simpa only [reversible_symmetric b U j] using reversible_row b U j

/-- The quadratic form of a diagonal operator is its eigenvalue-weighted coefficient mass. -/
theorem diagonal_quadratic (b : OrthonormalBasis I 𝕜 H) (D : H →ₗ[𝕜] H)
    (lam : I → ℝ) (hb : ∀ i, D (b i) = (lam i : 𝕜) • b i) (x : H) :
    RCLike.re (inner 𝕜 x (D x)) = ∑ i, lam i * ‖inner 𝕜 (b i) x‖ ^ 2 := by
  have he : D x = D (∑ i, b.repr x i • b i) := congrArg D (b.sum_repr x).symm
  rw [he]
  simp only [map_sum, map_smul, hb, smul_smul, inner_sum, inner_smul_right, map_sum,
    b.repr_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (inner 𝕜 (b i) x) (lam i : 𝕜), mul_assoc,
    RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm, norm_mul,
    norm_inner_symm x (b i), pow_two]

/-- The diagonal after unitary conjugation is computed by the literal transition matrix. -/
theorem conjugated_diagonal (b : OrthonormalBasis I 𝕜 H) (D : H →ₗ[𝕜] H)
    (lam : I → ℝ) (hb : ∀ i, D (b i) = (lam i : 𝕜) • b i)
    (U : H ≃ₗᵢ[𝕜] H) (i : I) :
    RCLike.re (inner 𝕜 (b i) (U (D (U.symm (b i))))) =
      ∑ j, lam j * transition b U i j := by
  have he : inner 𝕜 (b i) (U (D (U.symm (b i)))) =
      inner 𝕜 (U.symm (b i)) (D (U.symm (b i))) := by
    simpa only [U.apply_symm_apply] using
      U.inner_map_map (U.symm (b i)) (D (U.symm (b i)))
  rw [he, diagonal_quadratic b D lam hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [← transition, transition_inverse]

end Isoholonomic.LinearAlgebra.UnitaryTransition
