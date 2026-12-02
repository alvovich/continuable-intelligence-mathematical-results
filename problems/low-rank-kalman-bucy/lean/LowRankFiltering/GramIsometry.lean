import LowRankFiltering.GramCoordinates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! # Canonical Gram isometry
The Gram section of the existing cyclic-moment library, transferred without proof duplication.
-/
open scoped BigOperators Polynomial
namespace LowRankFiltering.Gram
noncomputable section
section Gram
variable {𝕜 ι E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
def gramSynthesis (f : ι → E) : (ι →₀ 𝕜) →ₗ[𝕜] E :=
  Finsupp.linearCombination 𝕜 f
theorem gramSynthesis_inner_eq (f : ι → E) (g : ι → F)
    (h : ∀ i j, inner 𝕜 (f i) (f j) = inner 𝕜 (g i) (g j))
    (a b : ι →₀ 𝕜) :
    inner 𝕜 (gramSynthesis (𝕜 := 𝕜) f a) (gramSynthesis (𝕜 := 𝕜) f b) =
      inner 𝕜 (gramSynthesis (𝕜 := 𝕜) g a) (gramSynthesis (𝕜 := 𝕜) g b) := by
  simp only [gramSynthesis, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.inner_sum, inner_smul_left, inner_smul_right, h]
theorem gramSynthesis_norm_eq (f : ι → E) (g : ι → F)
    (h : ∀ i j, inner 𝕜 (f i) (f j) = inner 𝕜 (g i) (g j))
    (a : ι →₀ 𝕜) : ‖gramSynthesis (𝕜 := 𝕜) f a‖ = ‖gramSynthesis (𝕜 := 𝕜) g a‖ := by
  rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜, gramSynthesis_inner_eq f g h]
theorem gramSynthesis_surjective (f : ι → E) (hf : Submodule.span 𝕜 (Set.range f) = ⊤) :
    Function.Surjective (gramSynthesis (𝕜 := 𝕜) f) := by
  rw [← LinearMap.range_eq_top, gramSynthesis, Finsupp.range_linearCombination]
  exact hf
theorem existsUnique_isometry_of_gram (f : ι → E) (g : ι → F)
    (hf : Submodule.span 𝕜 (Set.range f) = ⊤)
    (hg : Submodule.span 𝕜 (Set.range g) = ⊤)
    (h : ∀ i j, inner 𝕜 (f i) (f j) = inner 𝕜 (g i) (g j)) :
    ∃! U : E ≃ₗᵢ[𝕜] F, ∀ i, U (f i) = g i := by
  have hker : (gramSynthesis (𝕜 := 𝕜) f).ker = (gramSynthesis (𝕜 := 𝕜) g).ker := by
    ext a
    change gramSynthesis (𝕜 := 𝕜) f a = 0 ↔ gramSynthesis (𝕜 := 𝕜) g a = 0
    constructor
    · intro ha
      apply norm_eq_zero.mp
      rw [← gramSynthesis_norm_eq f g h, ha, norm_zero]
    · intro ha
      apply norm_eq_zero.mp
      rw [gramSynthesis_norm_eq f g h, ha, norm_zero]
  obtain ⟨U, hU, _⟩ := LowRankFiltering.Gram.same_kernel_coordinates
    (gramSynthesis (𝕜 := 𝕜) f) (gramSynthesis (𝕜 := 𝕜) g)
    (gramSynthesis_surjective f hf) (gramSynthesis_surjective g hg) hker
  have hnorm : ∀ x, ‖U x‖ = ‖x‖ := by
    intro x
    obtain ⟨a, rfl⟩ := gramSynthesis_surjective f hf x
    have he := LinearMap.congr_fun hU a
    change U (gramSynthesis (𝕜 := 𝕜) f a) = gramSynthesis (𝕜 := 𝕜) g a at he
    rw [he, gramSynthesis_norm_eq f g h]
  let I : E ≃ₗᵢ[𝕜] F := { U with norm_map' := hnorm }
  have hI : ∀ i, I (f i) = g i := by
    intro i
    have he := LinearMap.congr_fun hU (Finsupp.single i 1)
    change U (f i) = g i
    simpa only [LinearMap.comp_apply, gramSynthesis, Finsupp.linearCombination_single, one_smul,
      LinearEquiv.coe_coe]
      using he
  refine ⟨I, hI, ?_⟩
  intro V hV
  have he : V.toLinearMap = I.toLinearMap :=
    LinearMap.ext_on_range hf fun i => (hV i).trans (hI i).symm
  ext x
  exact LinearMap.congr_fun he x
end Gram
end
end LowRankFiltering.Gram
