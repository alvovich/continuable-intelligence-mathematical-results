import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
/-!
# Hilbert–Schmidt geometry

Basis-independent squared Frobenius norm and orthogonal compression estimates.
-/

namespace SpectralSupport
noncomputable section
variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [Fintype ι]

/-- Squared Hilbert–Schmidt norm, independent of an orthonormal basis. -/
def hsSq (T : E →ₗ[𝕜] F) : ℝ :=
  RCLike.re (LinearMap.trace 𝕜 E (T.adjoint.comp T))

/-- The trace definition equals the ordinary squared Frobenius norm in any orthonormal basis. -/
lemma hsSq_eq_sum (T : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) :
    hsSq T = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [hsSq, LinearMap.trace_eq_sum_inner _ b, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, T.adjoint_inner_right, inner_self_eq_norm_sq]

/-- The Gram trace is real, so taking its real part loses no information. -/
lemma trace_adjoint_comp_self_eq_hsSq (T : E →ₗ[𝕜] F) :
    LinearMap.trace 𝕜 E (T.adjoint.comp T) = (hsSq T : 𝕜) := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [hsSq_eq_sum T b, LinearMap.trace_eq_sum_inner _ b, RCLike.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, T.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

lemma hsSq_eq_sum_singularValues (T : E →ₗ[𝕜] F) :
    hsSq T = ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2 := by
  rw [hsSq, T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues rfl]
  apply Finset.sum_congr rfl
  intro i _
  exact (T.sq_singularValues_fin rfl i).symm

lemma hsSq_nonneg (T : E →ₗ[𝕜] F) : 0 ≤ hsSq T := by
  rw [hsSq_eq_sum_singularValues]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma starProjection_orthogonal_linear (U : Submodule 𝕜 E) :
    Uᗮ.starProjection.toLinearMap = 1 - U.starProjection.toLinearMap := by
  rw [Submodule.starProjection_orthogonal]
  rfl

lemma hsSq_comp_starProjection (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    hsSq (T.comp U.starProjection.toLinearMap) =
      RCLike.re (LinearMap.trace 𝕜 E
        (U.starProjection.toLinearMap.comp (T.adjoint.comp T))) := by
  let P := U.starProjection.toLinearMap
  have hPP : P.comp P = P := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
  have hPa : P.adjoint = P := U.starProjection_isSymmetric.adjoint_eq
  change hsSq (T.comp P) = _
  rw [hsSq, LinearMap.adjoint_comp, hPa]
  have heq : (P.comp T.adjoint).comp (T.comp P) =
      (P.comp (T.adjoint.comp T)).comp P := by
    simp only [LinearMap.comp_assoc]
  rw [heq, LinearMap.trace_comp_cycle' (T.adjoint.comp T) P P, hPP]

lemma hsSq_comp_starProjection_le (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    hsSq (T.comp U.starProjection.toLinearMap) ≤ hsSq T := by
  have hn := hsSq_nonneg (T.comp Uᗮ.starProjection.toLinearMap)
  rw [hsSq_comp_starProjection, starProjection_orthogonal_linear] at hn
  change 0 ≤ RCLike.re (LinearMap.trace 𝕜 E
    ((LinearMap.id - U.starProjection.toLinearMap).comp (T.adjoint.comp T))) at hn
  rw [LinearMap.sub_comp, LinearMap.id_comp, map_sub, map_sub] at hn
  rw [hsSq_comp_starProjection, hsSq]
  linarith

/-- The squared Hilbert–Schmidt norm is invariant under taking the adjoint. -/
theorem hsSq_adjoint (T : E →ₗ[𝕜] F) : hsSq T.adjoint = hsSq T := by
  rw [hsSq, LinearMap.adjoint_adjoint, hsSq, LinearMap.trace_comp_comm']

end
end SpectralSupport
