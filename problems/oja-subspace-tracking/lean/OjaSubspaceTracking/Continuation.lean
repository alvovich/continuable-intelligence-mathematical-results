import OjaSubspaceTracking.GlobalFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OjaSubspaceTracking

open Set Filter Metric
open scoped NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A finite-dimensional differential equation with a verified invariant norm bound has a
global solution on the right half-line. The bound only needs to hold for actual local
solutions from the given initial point. -/
theorem exists_global_flow_of_invariant_ball {F : ℝ → E → E} {a R : ℝ} {x₀ : E}
    (h₀ : ‖x₀‖ ≤ R)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ F p.1 p.2) (Ici a ×ˢ univ))
    (hLip : ∀ b ≥ a, ∃ K : ℝ≥0,
      ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (closedBall 0 (R + 1)))
    (hstay : ∀ (X : ℝ → E) (b : ℝ), a ≤ b → X a = x₀ →
      (∀ t ∈ Icc a b, HasDerivAt X (F t (X t)) t) → ‖X b‖ ≤ R) :
    ∃ X : ℝ → E, X a = x₀ ∧ ∀ t ≥ a, HasDerivAt X (F t (X t)) t ∧ ‖X t‖ ≤ R := by
  let S := R + 1
  have hR := (norm_nonneg x₀).trans h₀
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let F' (t : ℝ) (x : E) := F (max a t) x
  have hFc : Continuous (fun p : ℝ × E ↦ F' p.1 p.2) := by
    exact hcont.comp_continuous
      ((continuous_const.max continuous_fst).prodMk continuous_snd)
      (fun p ↦ ⟨le_max_left a p.1, trivial⟩)
  apply global_bounded_flow_of_finite ?_ ?_
  · intro b hb
    have hb₁ : a ≤ b + 1 := by linarith
    have hc : IsCompact (Icc (a - 1) (b + 1) ×ˢ closedBall (0 : E) S) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn hFc.continuousOn
    let L' : ℝ≥0 := L.toNNReal
    obtain ⟨K, hK⟩ := hLip (b + 1) hb₁
    have hCont (x : E) : ContinuousOn (F' · x) (Icc (a - 1) (b + 1)) :=
      (hFc.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hBound (t : ℝ) (ht : t ∈ Icc (a - 1) (b + 1)) (x : E) (hx : ‖x‖ ≤ S) :
        ‖F' t x‖ ≤ (L' : ℝ) := by
      exact (hL (t, x) ⟨ht, by simpa only [mem_closedBall, dist_zero_right] using hx⟩).trans
        (Real.le_coe_toNNReal L)
    have hLips (t : ℝ) (ht : t ∈ Icc (a - 1) (b + 1)) :
        LipschitzOnWith K (F' t) (closedBall 0 S) :=
      hK _ ⟨le_max_left a t, max_le hb₁ ht.2⟩
    obtain ⟨X, hX₀, hX⟩ := exists_finite_clipped_flow hb hS x₀ L' K hCont hBound hLips
    have hd (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt X (F t (radialClip S (X t))) t := by
      simpa only [F', max_eq_right ht.1] using hX t ht
    refine ⟨X, hX₀, unclip_flow (by dsimp [S]; linarith) (hX₀ ▸ h₀) hd ?_⟩
    intro t ht hd'
    exact hstay X t ht.1 hX₀ hd'
  · intro b hb
    obtain ⟨K, hK⟩ := hLip b hb
    refine ⟨K, fun t ht ↦ (hK t ht).mono ?_⟩
    exact closedBall_subset_closedBall (by linarith)

end

end OjaSubspaceTracking
