import LowRankFiltering.GramIsometry

/-! # A fixed minimal Gram model embeds canonically into every compatible realization -/
noncomputable section
namespace LowRankFiltering.GramEmbedding
open LowRankFiltering.Gram ContinuousLinearMap
variable {𝕜 I E F P : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup P] [InnerProductSpace 𝕜 P]

/-- Restricting the target to its actual feature span specializes the canonical Gram isometry.
Neither finiteness of the family nor finite dimension of either ambient space is needed. -/
theorem exists_unique_embedding (f : I → E) (g : I → F)
    (hf : Submodule.span 𝕜 (Set.range f) = ⊤)
    (hGram : ∀ i j, inner 𝕜 (f i) (f j) = inner 𝕜 (g i) (g j)) :
    ∃! U : E →ₗᵢ[𝕜] F, ∀ i, U (f i) = g i := by
  let N := Submodule.span 𝕜 (Set.range g)
  have hg (i : I) : g i ∈ N := Submodule.subset_span ⟨i, rfl⟩
  let gN : I → N := fun i => ⟨g i, hg i⟩
  have hgn : Submodule.span 𝕜 (Set.range gN) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff N hg).mpr rfl
  obtain ⟨W, hW, _⟩ := existsUnique_isometry_of_gram f gN hf hgn hGram
  let U := N.subtypeₗᵢ.comp W.toLinearIsometry
  have hU (i : I) : U (f i) = g i := congrArg Subtype.val (hW i)
  refine ⟨U, hU, ?_⟩
  intro V hV
  have he : V.toLinearMap = U.toLinearMap :=
    LinearMap.ext_on_range hf fun i => (hV i).trans (hU i).symm
  ext x
  exact LinearMap.congr_fun he x

end LowRankFiltering.GramEmbedding
