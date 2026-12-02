import DominatedMatrixGames.FiniteCone
import DominatedMatrixGames.InfiniteGame

namespace DominatedMatrixGames

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The actual singular gap gives the invariant growth control on a compact thickening. -/
theorem exists_thickening_productControl_of_jointOneDomination {K₀ : Set (RealMatrix d)}
    (hK₀ : IsCompact K₀) (hne : K₀.Nonempty) (hu : ∀ M ∈ K₀, IsUnit M)
    (hdom : JointOneDomination K₀) :
    ∃ r > 0, ∃ G : ProductControl (Metric.cthickening r K₀),
      G.kappa < 1 ∧
      (∃ M ∈ Metric.cthickening r K₀, G.minNorm = ‖M‖) ∧
      (∃ M ∈ Metric.cthickening r K₀, G.maxNorm = ‖M‖) := by
  obtain ⟨α, hα, hα₁, hquasi⟩ := quasiProduct_of_jointOneDomination hK₀ hne hu hdom
  obtain ⟨D, hD, θ, ⟨hθ, hθ₁⟩, hgap⟩ := hdom
  obtain ⟨hU, hUne, hUn, hUg⟩ := outputLimitSet_uniform_growth hne hu hD hθ hθ₁ hgap hquasi
  obtain ⟨l, hl, hsep⟩ := exists_outputLimitSet_separatingFunctional hne hu hθ hθ₁ hα hgap hUn hUg
  have hgen := fun M (hM : M ∈ K₀) ↦ outputLimitSet_mapsTo hK₀ hne hu hθ hθ₁ hgap hM
  have hlong := fun r hr hαr τ hτ ↦ normalized_long_words_enter_limit_neighborhood
    hu hθ hθ₁ (r := r) hr hαr hgap hU hUg (τ := τ) hτ
  obtain ⟨C, C₀, hC, hsub, hC₀, hnz, hhom, hcpt, htrap, hsep₀⟩ :=
    exists_strict_cone_of_attraction hK₀ hu hU hUne hUn hα hα₁ l hl hsep hUg hgen hlong
  obtain ⟨r, hr, G, _, hκ, hlo, hhi⟩ :=
    exists_productControl_of_strict_cone hK₀ hne hu hC hsub hC₀ hnz hhom hcpt htrap l hsep₀
  exact ⟨r, hr, G, hκ, hlo, hhi⟩

/-- A compact game lies within the common Hausdorff neighborhood when both action distances
are at most the specified radius. -/
def ActionSets.Near (S T : ActionSets d) (δ : ℝ) : Prop :=
  Metric.hausdorffDist S.minSet T.minSet ≤ δ ∧ Metric.hausdorffDist S.maxSet T.maxSet ≤ δ

/-- Competitive matrix products under joint one-domination.
The ordered finite and infinite payoffs are those of the actual Euclidean matrix-product game. -/
theorem competitive_matrix_products_under_jointOneDomination
    (S : ActionSets d) (hMin : ∀ A ∈ S.minSet, IsUnit A) (hMax : ∀ B ∈ S.maxSet, IsUnit B)
    (hdom : JointOneDomination S.roundProducts) :
    ∃ K : Set (RealMatrix d), IsCompact K ∧ ∃ G : ProductControl K,
      G.kappa < 1 ∧ (∃ M ∈ K, G.minNorm = ‖M‖) ∧ (∃ M ∈ K, G.maxNorm = ‖M‖) ∧
      ∃ δ > 0, ∃ captures : ∀ T : ActionSets d, S.Near T δ → ∀ a b, T.round a b ∈ K,
      (∀ (T : ActionSets d) (hT : S.Near T δ),
        let W := T.payoff G (captures T hT)
        Tendsto (fun n : ℕ ↦ W.finiteValue n / n) atTop (𝓝 W.rate) ∧
        (∀ n : ℕ, 0 < n →
          (W.finiteValue n - (-2 * Real.log G.kappa)) / n ≤ W.rate ∧
            W.rate ≤ W.finiteValue n / n) ∧
        (∀ ε > 0, ∃ σ : MinPolicy T.minSet T.maxSet, ∃ τ : MaxPolicy T.minSet T.maxSet, ∃ N : ℕ,
          ∀ w : List (T.minSet × T.maxSet), N ≤ w.length →
            (FollowsMin σ [] w → W.score w / w.length < W.rate + ε) ∧
            (FollowsMax τ [] w → W.rate - ε < W.score w / w.length)) ∧
        ((⨆ τ, ⨅ σ, W.liminfPayoff σ τ) = W.rate ∧
          (⨅ σ, ⨆ τ, W.liminfPayoff σ τ) = W.rate) ∧
        ((⨆ τ, ⨅ σ, W.limsupPayoff σ τ) = W.rate ∧
          (⨅ σ, ⨆ τ, W.limsupPayoff σ τ) = W.rate)) ∧
      (∀ (A B : ActionSets d) (hA : S.Near A δ) (hB : S.Near B δ) (Lmin Lmax : ℝ),
        (∀ a : A.minSet, ‖(a : RealMatrix d)‖ ≤ Lmin) →
        (∀ a : B.minSet, ‖(a : RealMatrix d)‖ ≤ Lmin) →
        (∀ b : A.maxSet, ‖(b : RealMatrix d)‖ ≤ Lmax) →
        (∀ b : B.maxSet, ‖(b : RealMatrix d)‖ ≤ Lmax) →
        let X := A.payoff G (captures A hA)
        let Y := B.payoff G (captures B hB)
        let Δ := (Lmax * Metric.hausdorffDist A.minSet B.minSet +
          Lmin * Metric.hausdorffDist A.maxSet B.maxSet) / (G.kappa ^ 4 * G.minNorm)
        |X.rate - Y.rate| ≤ Δ ∧ |Real.exp X.rate - Real.exp Y.rate| ≤ G.maxNorm * Δ ∧
        ∀ n : ℕ, 0 < n →
          (X.finiteValue n - (-2 * Real.log G.kappa)) / n - Δ ≤ Y.rate ∧
            Y.rate ≤ X.finiteValue n / n + Δ) := by
  obtain ⟨r, hr, G, hκ, hlo, hhi⟩ := exists_thickening_productControl_of_jointOneDomination
    S.roundProducts_compact S.roundProducts_nonempty (S.roundProducts_unit hMin hMax) hdom
  obtain ⟨δ, hδ, hround⟩ := S.exists_action_neighborhood_round_thickening hr
  have captures (T : ActionSets d) (hT : S.Near T δ) (a : T.minSet) (b : T.maxSet) :
      T.round a b ∈ Metric.cthickening r S.roundProducts := by
    exact hround T hT.1 hT.2 ⟨((a : RealMatrix d), (b : RealMatrix d)), ⟨a.prop, b.prop⟩, rfl⟩
  refine ⟨_, S.roundProducts_compact.cthickening, G, hκ, hlo, hhi, δ, hδ, captures, ?_, ?_⟩
  · intro T hT
    dsimp only
    let W := T.payoff G (captures T hT)
    refine ⟨W.mean_tendsto, fun n hn ↦ ?_, fun ε hε ↦ ?_, ?_, ?_⟩
    · rw [← G.logDefect_eq]
      exact W.rate_enclosure hn.ne'
    · obtain ⟨n, _, σ, τ, N, h⟩ := W.uniform_guarantees (half_pos hε)
      refine ⟨repeatMin n σ, repeatMax n τ, N, fun w hw ↦ ⟨fun hσ ↦ ?_, fun hτ ↦ ?_⟩⟩
      · linarith [(h w hw).1 hσ]
      · linarith [(h w hw).2 hτ]
    · exact W.infinite_values W.liminfPayoff (fun _ _ ↦ le_rfl) W.liminfPayoff_le_limsupPayoff
    · exact W.infinite_values W.limsupPayoff W.liminfPayoff_le_limsupPayoff (fun _ _ ↦ le_rfl)
  · intro A B hA hB Lmin Lmax _ hBmin hAmax _
    dsimp only
    have hL : 0 ≤ Lmin := by
      obtain ⟨a⟩ := (inferInstance : Nonempty B.minSet)
      exact (norm_nonneg _).trans (hBmin a)
    rw [← G.replacementScale_eq, ← G.logDefect_eq]
    exact ⟨A.log_rate_hausdorff G B (captures A hA) (captures B hB) hL hBmin hAmax,
      A.radius_hausdorff G B (captures A hA) (captures B hB) hL hBmin hAmax,
      fun _ hn ↦ A.nearby_rate_enclosure G B (captures A hA) (captures B hB) hL hBmin hAmax hn.ne'⟩

end

end DominatedMatrixGames
