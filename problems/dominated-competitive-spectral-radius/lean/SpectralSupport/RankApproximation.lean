import SpectralSupport.HilbertSchmidt
import SpectralSupport.SpectralApproximation
/-!
# Optimal rank approximation

Among maps of rank at most k, the squared Hilbert-Schmidt error is at least the tail sum of the
squared singular values beyond the first k.
The lower bound applies to every competitor, and spectral truncation attains it.
-/

namespace SpectralSupport
noncomputable section
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Squared singular-value tail, with empty tails allowed. -/
def singularTailSq (T : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank 𝕜 E) => k ≤ i.val),
    T.singularValues i ^ 2

omit [FiniteDimensional 𝕜 F] in
lemma finrank_ker_orthogonal (S : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 S.kerᗮ = Module.finrank 𝕜 S.range := by
  have h₁ := S.finrank_range_add_finrank_ker
  have h₂ := S.ker.finrank_add_finrank_orthogonal
  omega

theorem hsSq_rank_k_lower (T S : E →ₗ[𝕜] F) (k : ℕ)
    (hS : Module.finrank 𝕜 S.range ≤ k) :
    singularTailSq T k ≤ hsSq (T - S) := by
  let U := S.kerᗮ
  have hUk : Module.finrank 𝕜 U ≤ k := by
    simpa only [U, finrank_ker_orthogonal] using hS
  have hky := operator_ky_fan_tail (T.adjoint.comp T)
    T.isPositive_adjoint_comp_self U k hUk
  have hp : S.ker.starProjection.toLinearMap = 1 - U.starProjection.toLinearMap := by
    simpa only [U, Submodule.orthogonal_orthogonal] using starProjection_orthogonal_linear U
  rw [← hp, ← hsSq_comp_starProjection T S.ker] at hky
  have htail : singularTailSq T k ≤ hsSq (T.comp S.ker.starProjection.toLinearMap) := by
    simpa only [singularTailSq, T.sq_singularValues_fin rfl] using hky
  have hcomp : (T - S).comp S.ker.starProjection.toLinearMap =
      T.comp S.ker.starProjection.toLinearMap := by
    ext x
    have hz : S (S.ker.starProjection x) = 0 :=
      S.ker.starProjection_apply_mem x
    change T (S.ker.starProjection x) - S (S.ker.starProjection x) = T (S.ker.starProjection x)
    rw [hz, sub_zero]
  calc
    singularTailSq T k ≤ hsSq (T.comp S.ker.starProjection.toLinearMap) := htail
    _ = hsSq ((T - S).comp S.ker.starProjection.toLinearMap) := congrArg hsSq hcomp.symm
    _ ≤ hsSq (T - S) := hsSq_comp_starProjection_le (T - S) S.ker

/-- Truncation to the leading right singular subspace. -/
def rankTruncation (T : E →ₗ[𝕜] F) (k : ℕ) : E →ₗ[𝕜] F :=
  T.comp (leadingSubspace
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) k).starProjection.toLinearMap

lemma rankTruncation_rank_le (T : E →ₗ[𝕜] F) (k : ℕ) :
    Module.finrank 𝕜 (rankTruncation T k).range ≤ k := by
  let U := leadingSubspace (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) k
  change Module.finrank 𝕜 (T.comp U.starProjection.toLinearMap).range ≤ k
  rw [LinearMap.range_comp]
  have hr : U.starProjection.toLinearMap.range = U := Submodule.range_starProjection U
  rw [hr]
  exact (Submodule.finrank_map_le T U).trans
    ((finrank_leadingSubspace _ _).trans_le (Nat.min_le_left _ _))

lemma hsSq_rankTruncation_error (T : E →ₗ[𝕜] F) (k : ℕ) :
    hsSq (T - rankTruncation T k) = singularTailSq T k := by
  let U := leadingSubspace (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) k
  have hdiff : T - rankTruncation T k = T.comp Uᗮ.starProjection.toLinearMap := by
    rw [starProjection_orthogonal_linear]
    ext x
    change T x - T (U.starProjection x) = T (x - U.starProjection x)
    exact (T.map_sub x (U.starProjection x)).symm
  rw [hdiff, hsSq_comp_starProjection, starProjection_orthogonal_linear]
  have htrace := trace_leadingSubspace_residual_eq_tail
    (T.adjoint.comp T) T.isSymmetric_adjoint_comp_self k
  simpa only [singularTailSq, T.sq_singularValues_fin rfl, U] using htrace

/-- Attained optimum over all maps of rank at most k. -/
theorem rankTruncation_is_best (T : E →ₗ[𝕜] F) (k : ℕ) :
    Module.finrank 𝕜 (rankTruncation T k).range ≤ k ∧
    hsSq (T - rankTruncation T k) = singularTailSq T k ∧
    ∀ S : E →ₗ[𝕜] F, Module.finrank 𝕜 S.range ≤ k →
      hsSq (T - rankTruncation T k) ≤ hsSq (T - S) := by
  refine ⟨rankTruncation_rank_le T k, hsSq_rankTruncation_error T k, ?_⟩
  intro S hS
  rw [hsSq_rankTruncation_error]
  exact hsSq_rank_k_lower T S k hS

end
end SpectralSupport
