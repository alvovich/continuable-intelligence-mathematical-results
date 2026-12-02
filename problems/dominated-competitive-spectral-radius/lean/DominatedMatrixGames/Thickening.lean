import DominatedMatrixGames.Certificates
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Thickening

namespace DominatedMatrixGames

open Set
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

namespace ActionSets

/-- The literal set of one-round products in the displayed multiplication convention. -/
def roundProducts (S : ActionSets d) : Set (RealMatrix d) :=
  (fun p : RealMatrix d × RealMatrix d ↦ p.1 * p.2) '' (S.minSet ×ˢ S.maxSet)

omit [DecidableEq d] in
theorem roundProducts_compact (S : ActionSets d) : IsCompact S.roundProducts :=
  (S.minCompact.prod S.maxCompact).image (continuous_fst.mul continuous_snd)

omit [DecidableEq d] in
theorem roundProducts_nonempty (S : ActionSets d) : S.roundProducts.Nonempty :=
  (S.minNonempty.prod S.maxNonempty).image _

theorem roundProducts_unit (S : ActionSets d)
    (hA : ∀ A ∈ S.minSet, IsUnit A) (hB : ∀ B ∈ S.maxSet, IsUnit B) :
    ∀ X ∈ S.roundProducts, IsUnit X := by
  rintro X ⟨⟨A, B⟩, ⟨hAm, hBm⟩, rfl⟩
  exact (hA A hAm).mul (hB B hBm)

/-- Some compact closed thickening of the literal round products consists of invertible matrices. -/
theorem exists_compact_invertible_round_thickening (S : ActionSets d)
    (hA : ∀ A ∈ S.minSet, IsUnit A) (hB : ∀ B ∈ S.maxSet, IsUnit B) :
    ∃ r > 0, IsCompact (Metric.cthickening r S.roundProducts) ∧
      ∀ X ∈ Metric.cthickening r S.roundProducts, IsUnit X := by
  obtain ⟨r, hr, hd⟩ := S.roundProducts_compact.exists_cthickening_subset_open
    (Units.isOpen : IsOpen { X : RealMatrix d | IsUnit X }) (S.roundProducts_unit hA hB)
  exact ⟨r, hr, S.roundProducts_compact.cthickening, hd⟩

/-- All round products of sufficiently nearby compact action pairs lie in any prescribed
positive closed thickening of the reference round products. -/
theorem exists_action_neighborhood_round_thickening (S : ActionSets d) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ T : ActionSets d,
      Metric.hausdorffDist S.minSet T.minSet ≤ δ →
      Metric.hausdorffDist S.maxSet T.maxSet ≤ δ →
      T.roundProducts ⊆ Metric.cthickening r S.roundProducts := by
  obtain ⟨L₁, hL₁⟩ := S.minCompact.isBounded.exists_norm_le
  obtain ⟨L₂, hL₂⟩ := S.maxCompact.isBounded.exists_norm_le
  obtain ⟨a₀, ha₀⟩ := S.minNonempty
  obtain ⟨b₀, hb₀⟩ := S.maxNonempty
  have hL₁₀ := (norm_nonneg a₀).trans (hL₁ a₀ ha₀)
  have hL₂₀ := (norm_nonneg b₀).trans (hL₂ b₀ hb₀)
  let L := L₁ + L₂ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  let δ := min 1 (r / L)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr hL)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδr : δ * L ≤ r := (le_div_iff₀ hL).mp (min_le_right _ _)
  refine ⟨δ, hδ, fun T hA hB ↦ ?_⟩
  rintro X ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  obtain ⟨a', ha'⟩ := (compact_matches S.minCompact T.minCompact
    S.minNonempty T.minNonempty).2 ⟨a, ha⟩
  obtain ⟨b', hb'⟩ := (compact_matches S.maxCompact T.maxCompact
    S.maxNonempty T.maxNonempty).2 ⟨b, hb⟩
  have ha_diff : ‖a - (a' : RealMatrix d)‖ ≤ δ := (norm_sub_rev _ _).trans_le (ha'.trans hA)
  have hb_diff : ‖b - (b' : RealMatrix d)‖ ≤ δ := (norm_sub_rev _ _).trans_le (hb'.trans hB)
  have hb_bound : ‖b‖ ≤ L₂ + 1 := by
    calc
      ‖b‖ = ‖(b - (b' : RealMatrix d)) + b'‖ := by rw [sub_add_cancel]
      _ ≤ ‖b - (b' : RealMatrix d)‖ + ‖(b' : RealMatrix d)‖ := norm_add_le _ _
      _ ≤ L₂ + 1 := by linarith [hb_diff.trans hδ₁, hL₂ _ b'.prop]
  have hround : ‖a * b - (a' : RealMatrix d) * b'‖ ≤ δ * L := by
    apply (round_dist_le _ _ _ _).trans
    have h₁ := mul_le_mul ha_diff hb_bound (norm_nonneg _) hδ.le
    have h₂ := mul_le_mul (hL₁ _ a'.prop) hb_diff (norm_nonneg _) hL₁₀
    dsimp [L]
    nlinarith only [h₁, h₂]
  apply Metric.mem_cthickening_of_dist_le _ ((a' : RealMatrix d) * b') _ _
  · exact ⟨((a' : RealMatrix d), (b' : RealMatrix d)), ⟨a'.prop, b'.prop⟩, rfl⟩
  · simpa only [dist_eq_norm] using hround.trans hδr

end ActionSets

end DominatedMatrixGames
