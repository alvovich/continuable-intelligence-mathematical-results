import OjaSubspaceTracking.PlaneAngle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace OjaSubspaceTracking

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
theorem directedPlaneSine_nonneg (F E : Set H) : 0 ≤ directedPlaneSine F E := by
  unfold directedPlaneSine
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, _, rfl⟩
  exact div_nonneg Metric.infDist_nonneg (norm_nonneg _)

theorem infDist_submodule_eq_norm (E : Submodule ℂ H) [E.HasOrthogonalProjection] (x : H) :
    Metric.infDist x (E : Set H) = ‖x - E.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf, E.starProjection_minimal x]
  simp only [dist_eq_norm]
  rfl

/-- The normalized-distance definition equals the projection operator norm used in the note. -/
theorem directedPlaneSine_eq_projection_norm (F E : Submodule ℂ H)
    [F.HasOrthogonalProjection] [E.HasOrthogonalProjection] :
    directedPlaneSine (F : Set H) (E : Set H) =
      ‖(ContinuousLinearMap.id ℂ H - E.starProjection).comp F.starProjection‖ := by
  let A := (ContinuousLinearMap.id ℂ H - E.starProjection).comp F.starProjection
  let S := {v : ℝ | ∃ x ∈ (F : Set H), x ≠ 0 ∧
    v = Metric.infDist x (E : Set H) / ‖x‖}
  have hb (v : ℝ) (hv : v ∈ S) : v ≤ ‖A‖ := by
    obtain ⟨x, hx, _, rfl⟩ := hv
    rw [infDist_submodule_eq_norm]
    have hFx : F.starProjection x = x := F.starProjection_eq_self_iff.mpr hx
    have h := A.ratio_le_opNorm x
    change ‖F.starProjection x - E.starProjection (F.starProjection x)‖ / ‖x‖ ≤ _ at h
    rwa [hFx] at h
  have hU : BddAbove S := ⟨_, hb⟩
  change sSup S = ‖A‖
  apply le_antisymm
  · obtain he | hs := Set.eq_empty_or_nonempty S
    · rw [he, Real.sSup_empty]
      exact norm_nonneg _
    · exact csSup_le hs hb
  · have hNonneg : 0 ≤ sSup S := directedPlaneSine_nonneg _ _
    apply A.opNorm_le_bound hNonneg
    intro x
    let y := F.starProjection x
    by_cases h : y = 0
    · change ‖y - E.starProjection y‖ ≤ _
      simpa [h] using mul_nonneg hNonneg (norm_nonneg x)
    have hy : y ∈ F := F.starProjection_apply_mem x
    have hd : Metric.infDist y (E : Set H) / ‖y‖ ∈ S := ⟨y, hy, h, rfl⟩
    have hI := (div_le_iff₀ (norm_pos_iff.mpr h)).mp (le_csSup hU hd)
    change ‖y - E.starProjection y‖ ≤ _
    rw [← infDist_submodule_eq_norm]
    exact hI.trans (mul_le_mul_of_nonneg_left (F.norm_starProjection_apply_le x) hNonneg)

end OjaSubspaceTracking
