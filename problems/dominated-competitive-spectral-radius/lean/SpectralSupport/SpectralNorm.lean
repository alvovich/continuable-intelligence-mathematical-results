import SpectralSupport.SpectralMinMax
import SpectralSupport.RankApproximation

/-! # The operator-norm endpoint of the existing spectral truncation

This is the rectangular operator-norm bridge needed by Reserve A.8.5, not the
Hilbert--Schmidt tail theorem. The same ordered basis and rank truncation are reused.
-/
noncomputable section
namespace SpectralSupport
open Module LinearMap SpectralSupport
open SpectralSupport.SpectralMinMax
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The existing Gram operator measures the square of the original norm. -/
theorem gram_norm_sq (T : E →ₗ[ℝ] F) (x : E) :
    ⟪x, (T.adjoint.comp T) x⟫_ℝ = ‖T x‖ ^ 2 := by
  rw [LinearMap.comp_apply, T.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Every rank-k rectangular approximant has error at least the next singular value. -/
theorem singularValue_le_opNorm_error (T S : E →ₗ[ℝ] F) (k : ℕ)
    (hS : finrank ℝ S.range ≤ k) :
    T.singularValues k ≤ ‖(T - S).toContinuousLinearMap‖ := by
  by_cases hk : k < finrank ℝ E
  · rw [T.singularValues_of_lt rfl hk]
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _, ?_⟩
    apply eigenvalue_le_of_subspace (T.adjoint.comp T) T.isSymmetric_adjoint_comp_self
      ⟨k, hk⟩ S.ker (‖(T - S).toContinuousLinearMap‖ ^ 2)
    · have hdim := S.finrank_range_add_finrank_ker
      change finrank ℝ E ≤ k + finrank ℝ S.ker
      omega
    · intro x hx
      have hb := (T - S).toContinuousLinearMap.le_opNorm x
      change ‖T x - S x‖ ≤ _ at hb
      rw [show S x = 0 from hx, sub_zero] at hb
      simpa only [RCLike.re_to_real, gram_norm_sq, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) hb 2
  · rw [T.singularValues_of_finrank_le (le_of_not_gt hk)]
    exact norm_nonneg _

/-- Truncation attains the operator-norm bound, including zero dimensions and oversized budgets. -/
theorem opNorm_rankTruncation_error (T : E →ₗ[ℝ] F) (k : ℕ) :
    ‖(T - rankTruncation T k).toContinuousLinearMap‖ = T.singularValues k := by
  apply le_antisymm _ (singularValue_le_opNorm_error T _ k (rankTruncation_rank_le T k))
  let U := leadingSubspace (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) k
  have he (x : E) : (T - rankTruncation T k) x = T (Uᗮ.starProjection x) := by
    change T x - T (U.starProjection x) = T (Uᗮ.starProjection x)
    rw [Submodule.starProjection_orthogonal_val, map_sub]
  by_cases hk : k < finrank ℝ E
  · apply ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg k)
    intro x
    change ‖(T - rankTruncation T k) x‖ ≤ _
    rw [he]
    have hr := trailing_rayleigh (T.adjoint.comp T) T.isSymmetric_adjoint_comp_self
      ⟨k, hk⟩ (Uᗮ.starProjection_apply_mem x)
    simp only [RCLike.re_to_real, gram_norm_sq] at hr
    have hs := T.sq_singularValues_of_lt rfl hk
    have hp := Uᗮ.norm_starProjection_apply_le x
    have hsq : ‖T (Uᗮ.starProjection x)‖ ^ 2 ≤ (T.singularValues k * ‖x‖) ^ 2 := by
      rw [mul_pow, hs]
      exact hr.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hp 2)
        (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl ⟨k, hk⟩))
    exact le_of_sq_le_sq hsq (mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x))
  · have hU : U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_leadingSubspace, Nat.min_eq_right (le_of_not_gt hk)]
    have hz : T - rankTruncation T k = 0 := by
      ext x
      rw [he, hU]
      simp
    rw [hz, map_zero, norm_zero, T.singularValues_of_finrank_le (le_of_not_gt hk)]

/-- Adjoint transport preserves the operator norm on the same finite-dimensional spaces. -/
theorem norm_adjoint_linear (T : E →ₗ[ℝ] F) :
    ‖T.adjoint.toContinuousLinearMap‖ = ‖T.toContinuousLinearMap‖ := by
  rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]

end SpectralSupport
