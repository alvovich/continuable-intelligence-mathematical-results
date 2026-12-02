import DominatedMatrixGames.Thickening
import SpectralSupport.SpectralNorm

namespace DominatedMatrixGames

open SpectralSupport
open ContinuousLinearMap InnerProductSpace Module
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuousLinearMap_recover (A : E →L[ℝ] E) :
    A.toLinearMap.toContinuousLinearMap = A := by
  ext x
  rfl

/-- The maximal singular value in Mathlib's zero-based sequence is the operator norm. -/
theorem top_singularValue_eq_opNorm (A : E →L[ℝ] E) : A.toLinearMap.singularValues 0 = ‖A‖ := by
  let T := A.toLinearMap
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have htrunc : rankTruncation T 0 = 0 := by
    apply b.toBasis.ext
    intro i
    change T ((leadingSubspace b 0).starProjection (b i)) = 0
    rw [leadingSubspace_starProjection_basis]
    simp
  simpa [htrunc, T, continuousLinearMap_recover] using (opNorm_rankTruncation_error T 0).symm

/-- A top right singular vector gives the exact rank-one truncation in operator norm. -/
theorem exists_top_singularVector_and_rankOne_error (A : E →L[ℝ] E) (hE : 0 < finrank ℝ E) :
    ∃ e : E, ‖e‖ = 1 ∧ ‖A e‖ = ‖A‖ ∧
      ‖A - rankOne ℝ (A e) e‖ = A.toLinearMap.singularValues 1 := by
  let T := A.toLinearMap
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis rfl
  let o : Fin (finrank ℝ E) := ⟨0, hE⟩
  let e := b o
  have he : ‖e‖ = 1 := b.norm_eq_one o
  have hAe : ‖A e‖ = ‖A‖ := by
    have hs : ‖A (b o)‖ ^ 2 = T.singularValues 0 ^ 2 := by
      change ‖T (b o)‖ ^ 2 = T.singularValues (o : ℕ) ^ 2
      rw [← gram_norm_sq T, hT.apply_eigenvectorBasis rfl o,
        inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
      simpa using (T.sq_singularValues_fin rfl o).symm
    rw [top_singularValue_eq_opNorm] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  have htrunc : rankTruncation T 1 = (rankOne ℝ (A e) e).toLinearMap := by
    apply b.toBasis.ext
    intro i
    change T ((leadingSubspace b 1).starProjection (b i)) = rankOne ℝ (A e) e (b i)
    rw [leadingSubspace_starProjection_basis, rankOne_apply]
    have hEq : (i : ℕ) < 1 ↔ o = i := by
      constructor
      · intro hi
        apply Fin.ext
        exact (Nat.lt_one_iff.mp hi).symm
      · rintro rfl
        exact Nat.zero_lt_one
    rw [show inner ℝ e (b i) = if o = i then 1 else 0 from b.inner_eq_ite o i]
    by_cases hi : o = i
    · subst i
      simp [e, T, o]
    · rw [if_neg (hEq.not.mpr hi), if_neg hi, map_zero, zero_smul]
  refine ⟨e, he, hAe, ?_⟩
  simpa [htrunc, T, continuousLinearMap_recover] using opNorm_rankTruncation_error T 1

/-- The original first singular gap produces norm-one rank-one approximants of normalized
products with the same exponential error, before any invariant cone is constructed. -/
theorem normalized_opNorm_gap_rankOne (A : E →L[ℝ] E) (hA : A ≠ 0)
    (hE : 0 < finrank ℝ E) {ε : ℝ}
    (hgap : A.toLinearMap.singularValues 1 ≤ ε * A.toLinearMap.singularValues 0) :
    ∃ e f : E, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ A e = ‖A‖ • f ∧
      ‖‖A‖⁻¹ • A - rankOne ℝ f e‖ ≤ ε := by
  obtain ⟨e, he, hAe, herr⟩ := exists_top_singularVector_and_rankOne_error A hE
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let f := ‖A‖⁻¹ • A e
  have hf : ‖f‖ = 1 := by
    rw [show f = ‖A‖⁻¹ • A e by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      hAe, inv_mul_cancel₀ hp.ne']
  have hAf : A e = ‖A‖ • f := by
    rw [show f = ‖A‖⁻¹ • A e by rfl, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  refine ⟨e, f, he, hf, hAf, ?_⟩
  have hR : rankOne ℝ f e = ‖A‖⁻¹ • rankOne ℝ (A e) e := by
    ext x
    simp [f, smul_smul, mul_comm]
  rw [hR, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), herr,
    inv_mul_eq_div]
  rw [top_singularValue_eq_opNorm] at hgap
  exact (div_le_iff₀ hp).mpr hgap

end

end DominatedMatrixGames
