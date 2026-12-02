import OjaSubspaceTracking.FiniteFlow
import Mathlib.Analysis.ODE.Gronwall

namespace OjaSubspaceTracking

open Set Filter Metric
open scoped NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unique evolution on the overlap of two bounded solutions of the same continuous field. -/
theorem bounded_flows_agree {F : ℝ → E → E} {a b R : ℝ} {K : ℝ≥0}
    {X Y : ℝ → E} (h0 : X a = Y a)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (F t (X t)) t ∧ ‖X t‖ ≤ R)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (F t (Y t)) t ∧ ‖Y t‖ ≤ R)
    (hLip : ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (closedBall 0 R)) :
    ∀ t ∈ Icc a b, X t = Y t := by
  have hCont : ContinuousOn (fun t ↦ X t - Y t) (Icc a b) := by
    intro t ht
    exact ((hX t ht).1.sub (hY t ht).1).continuousAt.continuousWithinAt
  have hDer (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt (fun t ↦ X t - Y t) (F t (X t) - F t (Y t)) (Ici t) t := by
    let ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    exact ((hX t ht').1.sub (hY t ht').1).hasDerivWithinAt
  have hLip' (t : ℝ) (ht : t ∈ Ico a b) :
      ‖F t (X t) - F t (Y t)‖ ≤ (K : ℝ) * ‖X t - Y t‖ := by
    let ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hX' : X t ∈ closedBall (0 : E) R := by simpa [mem_closedBall] using (hX t ht').2
    have hY' : Y t ∈ closedBall (0 : E) R := by simpa [mem_closedBall] using (hY t ht').2
    simpa only [dist_eq_norm] using (hLip t ht').dist_le_mul _ hX' _ hY'
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hCont hDer
    (sub_eq_zero.mpr h0) hLip'
  exact fun t ht ↦ sub_eq_zero.mp (h t ht)

/-- Compatible compact solutions give a single solution on the entire right half-line.
The full derivative at the initial time is taken from the same finite solution on its left. -/
theorem global_bounded_flow_of_finite {F : ℝ → E → E} {a R : ℝ} {x₀ : E}
    (hFin : ∀ b ≥ a, ∃ X : ℝ → E, X a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivAt X (F t (X t)) t ∧ ‖X t‖ ≤ R)
    (hLip : ∀ b ≥ a, ∃ K : ℝ≥0,
      ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (closedBall 0 R)) :
    ∃ W : ℝ → E, W a = x₀ ∧ ∀ t ≥ a, HasDerivAt W (F t (W t)) t ∧ ‖W t‖ ≤ R := by
  choose X hX₀ hX using hFin
  have h1 : a ≤ a + 1 := by linarith
  have hB (t : ℝ) : a ≤ max a t + 1 := (le_max_left a t).trans (by linarith)
  let W (t : ℝ) := if a ≤ t then X (max a t + 1) (hB t) t else X (a + 1) h1 t
  have hEq (b : ℝ) (hb : a ≤ b) (t : ℝ) (ht : t ∈ Icc a b) : W t = X b hb t := by
    have htn : t ≤ max a t + 1 := (le_max_right a t).trans (by linarith)
    have hmin : a ≤ min b (max a t + 1) := le_min hb (hB t)
    obtain ⟨K, hK⟩ := hLip _ hmin
    have hm₁ : Icc a (min b (max a t + 1)) ⊆ Icc a b := Icc_subset_Icc_right (min_le_left _ _)
    have hm₂ : Icc a (min b (max a t + 1)) ⊆ Icc a (max a t + 1) :=
      Icc_subset_Icc_right (min_le_right _ _)
    have hA := bounded_flows_agree ((hX₀ _ (hB t)).trans (hX₀ b hb).symm)
      (fun u hu ↦ hX _ (hB t) u (hm₂ hu)) (fun u hu ↦ hX b hb u (hm₁ hu)) hK
    rw [show W t = X (max a t + 1) (hB t) t from if_pos ht.1]
    exact hA t ⟨ht.1, le_min ht.2 htn⟩
  refine ⟨W, (hEq (a + 1) h1 a ⟨le_rfl, h1⟩).trans (hX₀ (a + 1) h1), fun t ht ↦ ?_⟩
  by_cases hta : a = t
  · subst t
    let Y := X (a + 1) h1
    have hY := hX (a + 1) h1 a ⟨le_rfl, h1⟩
    have hEv : W =ᶠ[𝓝 a] Y := by
      filter_upwards [Iio_mem_nhds (by linarith : a < a + 1)] with u hu
      by_cases hua : a ≤ u
      · exact hEq _ h1 _ ⟨hua, hu.le⟩
      · exact if_neg hua
    rw [hEq (a + 1) h1 a ⟨le_rfl, h1⟩]
    exact ⟨hY.1.congr_of_eventuallyEq hEv, hY.2⟩
  · let b := t + 1
    have hb : a ≤ b := by dsimp [b]; linarith
    have htt : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht hta, by dsimp [b]; linarith⟩
    have htt' : t ∈ Icc a b := ⟨htt.1.le, htt.2.le⟩
    have hEv : W =ᶠ[𝓝 t] X b hb := by
      filter_upwards [Ioo_mem_nhds htt.1 htt.2] with u hu
      exact hEq b hb u ⟨hu.1.le, hu.2.le⟩
    rw [hEq b hb t htt']
    exact ⟨(hX b hb t htt').1.congr_of_eventuallyEq hEv, (hX b hb t htt').2⟩

end

end OjaSubspaceTracking
