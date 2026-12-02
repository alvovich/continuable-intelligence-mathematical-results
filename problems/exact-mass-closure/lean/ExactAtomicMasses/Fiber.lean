import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Module

/-! # Correcting the moment coordinate in a converging lifted fiber -/

namespace ExactAtomicMasses

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exact fiber over a point of the first coordinate. -/
def fiber (C : Set (E × F)) (y : E) : Set F := {u | (y, u) ∈ C}

/-- Taking the closure commutes with a fiber when a relative ball in the projected set
allows correction and the second coordinates of the correction points are bounded.
The projected relative ball is stated in its radial form. -/
theorem closure_fiber_eq {C : Set (E × F)} (hC : Convex ℝ C) {y : E}
    {r M : ℝ} (hr : 0 < r)
    (hradial : ∀ p ∈ C, ∃ z ∈ C, ‖z.2‖ ≤ M ∧
      z.1 = y + (r / ‖y - p.1‖) • (y - p.1)) :
    closure (fiber C y) = fiber (closure C) y := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hu => subset_closure hu)
      (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
  · intro u hu
    obtain ⟨p, hp, hp_lim⟩ := mem_closure_iff_seq_limit.mp hu
    choose z hz hz_bound hz_fst using fun n => hradial (p n) (hp n)
    let dist (n : ℕ) := ‖y - (p n).1‖
    let lam (n : ℕ) := dist n / (r + dist n)
    let w (n : ℕ) := (1 - lam n) • p n + lam n • z n
    have hdist (n : ℕ) : 0 ≤ dist n := norm_nonneg _
    have hden (n : ℕ) : 0 < r + dist n := add_pos_of_pos_of_nonneg hr (hdist n)
    have hlam₀ (n : ℕ) : 0 ≤ lam n := div_nonneg (hdist n) (hden n).le
    have hlam₁ (n : ℕ) : lam n ≤ 1 := (div_le_one (hden n)).2 (le_add_of_nonneg_left hr.le)
    have hw (n : ℕ) : w n ∈ C := hC (hp n) (hz n) (sub_nonneg.mpr (hlam₁ n))
      (hlam₀ n) (sub_add_cancel 1 _)
    have hw_fst (n : ℕ) : (w n).1 = y := by
      change (1 - lam n) • (p n).1 + lam n • (z n).1 = y
      rw [hz_fst n]
      by_cases hd : dist n = 0
      · have hpy : (p n).1 = y := (sub_eq_zero.mp (norm_eq_zero.mp hd)).symm
        simp [lam, hd, hpy]
      · change (1 - lam n) • (p n).1 + lam n • (y + (r / dist n) • (y - (p n).1)) = y
        have hl : lam n * (r / dist n) = 1 - lam n := by
          dsimp only [lam]
          field_simp [(hden n).ne', hd]
          ring
        rw [smul_add, smul_smul, hl]
        module
    have hpy : Tendsto (fun n => (p n).1) atTop (𝓝 y) := (continuous_fst.tendsto _).comp hp_lim
    have hpu : Tendsto (fun n => (p n).2) atTop (𝓝 u) := (continuous_snd.tendsto _).comp hp_lim
    have hd_lim : Tendsto dist atTop (𝓝 0) := by
      simpa only [dist, sub_self, norm_zero] using ((tendsto_const_nhds (x := y)).sub hpy).norm
    have hlam_lim : Tendsto lam atTop (𝓝 0) := by
      change Tendsto (dist / (fun n => r + dist n)) atTop (𝓝 0)
      simpa only [add_zero, zero_div] using
        hd_lim.div ((tendsto_const_nhds (x := r)).add hd_lim) (by simpa using hr.ne')
    have hz_lim : Tendsto (fun n => lam n • (z n).2) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_)
        (show Tendsto (fun n => lam n * M) atTop (𝓝 0) by
          simpa only [zero_mul] using hlam_lim.mul tendsto_const_nhds)
      rw [norm_smul, Real.norm_of_nonneg (hlam₀ n)]
      exact mul_le_mul_of_nonneg_left (hz_bound n) (hlam₀ n)
    apply mem_closure_of_tendsto
      (f := fun n => (w n).2) (b := atTop)
    · change Tendsto (fun n => (1 - lam n) • (p n).2 + lam n • (z n).2) atTop (𝓝 u)
      simpa only [sub_zero, one_smul, add_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim).smul hpu).add hz_lim
    · exact Eventually.of_forall fun n => by
        change (y, (w n).2) ∈ C
        rw [← hw_fst n]
        exact hw n


/-- A relative ball in the projected affine space supplies the correction points. -/
theorem closure_fiber_of_relative_ball {C : Set (E × F)} (hC : Convex ℝ C) {y : E}
    (V : Submodule ℝ E) {r M : ℝ} (hr : 0 < r)
    (hdirection : ∀ p ∈ C, y - p.1 ∈ V)
    (hball : ∀ v ∈ V, ‖v‖ ≤ r → ∃ u, (y + v, u) ∈ C)
    (hbound : ∀ p ∈ C, ‖p.2‖ ≤ M) :
    closure (fiber C y) = fiber (closure C) y := by
  apply closure_fiber_eq hC (M := M) hr
  intro p hp
  let v : E := (r / ‖y - p.1‖) • (y - p.1)
  have hv : v ∈ V := V.smul_mem _ (hdirection p hp)
  have hvn : ‖v‖ ≤ r := by
    by_cases hd : ‖y - p.1‖ = 0
    · simp [v, hd, hr.le]
    · dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)), div_mul_cancel₀ _ hd]
  obtain ⟨u, hu⟩ := hball v hv hvn
  exact ⟨(y + v, u), hu, hbound _ hu, rfl⟩

/-- Closing the atom set and taking its convex hull gives the closed convex hull if the
resulting convex hull is closed. -/
theorem closure_hull_eq_hull_closure (A : Set (E × F))
    (h : IsClosed (convexHull ℝ (closure A))) :
    closure (convexHull ℝ A) = convexHull ℝ (closure A) := by
  apply Subset.antisymm
  · exact closure_minimal (convexHull_mono subset_closure) h
  · exact convexHull_min (closure_mono (subset_convexHull ℝ A))
      (convex_convexHull ℝ A).closure

/-- Off-point limits already representable by the original lifted atoms add no new
convex combinations. -/
theorem hull_union_closure_eq {A B : Set (E × F)}
    (h : closure A ⊆ convexHull ℝ (A ∪ B)) :
    convexHull ℝ (closure A ∪ B) = convexHull ℝ (A ∪ B) := by
  apply Subset.antisymm
  · exact convexHull_min
      (union_subset h (subset_union_right.trans (subset_convexHull ℝ (A ∪ B))))
      (convex_convexHull ℝ (A ∪ B))
  · exact convexHull_mono (union_subset_union_left B subset_closure)

/-- Closing the off-point atoms gives the exact closed fiber when the at-point atoms
are closed and the relative-ball and boundedness hypotheses hold. -/
theorem closure_offpoint_fiber {A B : Set (E × F)} {y : E}
    (V : Submodule ℝ E) {r M : ℝ} (hr : 0 < r)
    (hdirection : ∀ p ∈ convexHull ℝ (A ∪ B), y - p.1 ∈ V)
    (hball : ∀ v ∈ V, ‖v‖ ≤ r → ∃ u, (y + v, u) ∈ convexHull ℝ (A ∪ B))
    (hbound : ∀ p ∈ convexHull ℝ (A ∪ B), ‖p.2‖ ≤ M)
    (hB : IsClosed B) (hclosed : IsClosed (convexHull ℝ (closure A ∪ B))) :
    closure (fiber (convexHull ℝ (A ∪ B)) y) = fiber (convexHull ℝ (closure A ∪ B)) y := by
  rw [closure_fiber_of_relative_ball (convex_convexHull ℝ _) V hr hdirection hball hbound]
  have hset : closure (A ∪ B) = closure A ∪ B := by rw [closure_union, hB.closure_eq]
  have hclosure := closure_hull_eq_hull_closure (A ∪ B) (by rw [hset]; exact hclosed)
  rw [hclosure, hset]

/-- Replacing each new off-point limit by an actual convex combination ensures closedness. -/
theorem isClosed_offpoint_fiber_of_substitution {A B : Set (E × F)} {y : E}
    (V : Submodule ℝ E) {r M : ℝ} (hr : 0 < r)
    (hdirection : ∀ p ∈ convexHull ℝ (A ∪ B), y - p.1 ∈ V)
    (hball : ∀ v ∈ V, ‖v‖ ≤ r → ∃ u, (y + v, u) ∈ convexHull ℝ (A ∪ B))
    (hbound : ∀ p ∈ convexHull ℝ (A ∪ B), ‖p.2‖ ≤ M)
    (hB : IsClosed B) (hclosed : IsClosed (convexHull ℝ (closure A ∪ B)))
    (hsub : closure A ⊆ convexHull ℝ (A ∪ B)) : IsClosed (fiber (convexHull ℝ (A ∪ B)) y) := by
  rw [← closure_eq_iff_isClosed,
    closure_offpoint_fiber V hr hdirection hball hbound hB hclosed, hull_union_closure_eq hsub]

end ExactAtomicMasses
