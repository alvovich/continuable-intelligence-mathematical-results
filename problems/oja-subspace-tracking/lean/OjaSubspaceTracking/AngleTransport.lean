import OjaSubspaceTracking.PhysicalRadii

namespace OjaSubspaceTracking

open Set WithLp Matrix

variable {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
  [NormedSpace ℂ H] [NormedSpace ℂ G]

private theorem distance_image_le (L : H →L[ℂ] G) (E : Set H) (h₀ : 0 ∈ E) (x : H) :
    Metric.infDist (L x) (L '' E) ≤ ‖L‖ * Metric.infDist x E := by
  by_cases h : ‖L‖ = 0
  · have hL : L = 0 := norm_eq_zero.mp h
    subst L
    have hx : (0 : G) ∈ (fun _ : H ↦ (0 : G)) '' E := ⟨0, h₀, rfl⟩
    simpa using (Metric.infDist_zero_of_mem hx).le
  have hL : 0 < ‖L‖ := (norm_pos_iff.mpr (fun he ↦ h (he ▸ norm_zero)))
  rw [mul_comm]
  apply (div_le_iff₀ hL).mp
  apply (Metric.le_infDist ⟨0, h₀⟩).mpr
  intro y hy
  apply (div_le_iff₀ hL).mpr
  rw [dist_eq_norm, mul_comm]
  have hDist := Metric.infDist_le_dist_of_mem (x := L x) (s := L '' E)
    (mem_image_of_mem L hy)
  rw [dist_eq_norm, ← map_sub] at hDist
  exact hDist.trans (L.le_opNorm (x - y))

/-- Change of coordinates transports the directed sine with the exact norm product. -/
theorem directed_sine_image_le (L : H →L[ℂ] G) (J : G →L[ℂ] H)
    (hJL : ∀ x, J (L x) = x) (F E : Set H) (h₀ : 0 ∈ E) :
    directedPlaneSine (L '' F) (L '' E) ≤ ‖L‖ * ‖J‖ * directedPlaneSine F E := by
  let S := {v : ℝ | ∃ x ∈ F, x ≠ 0 ∧ v = Metric.infDist x E / ‖x‖}
  have hS : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro v ⟨x, _, hn, rfl⟩
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    simpa only [one_mul, dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x) h₀
  let T := {v : ℝ | ∃ x ∈ L '' F, x ≠ 0 ∧ v = Metric.infDist x (L '' E) / ‖x‖}
  change sSup T ≤ ‖L‖ * ‖J‖ * sSup S
  obtain he | hn := Set.eq_empty_or_nonempty T
  · rw [he, Real.sSup_empty]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (directedPlaneSine_nonneg F E)
  apply csSup_le hn
  rintro v ⟨y, ⟨x, hx, rfl⟩, hy, rfl⟩
  have hxn : x ≠ 0 := fun h ↦ hy (by rw [h, map_zero])
  have hv : Metric.infDist x E / ‖x‖ ∈ S := ⟨x, hx, hxn, rfl⟩
  have hs := (div_le_iff₀ (norm_pos_iff.mpr hxn)).mp (le_csSup hS hv)
  have hJx : ‖x‖ ≤ ‖J‖ * ‖L x‖ := by simpa only [hJL] using J.le_opNorm (L x)
  apply (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr
  calc
    _ ≤ ‖L‖ * Metric.infDist x E := distance_image_le L E h₀ x
    _ ≤ ‖L‖ * (sSup S * ‖x‖) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ ‖L‖ * (sSup S * (‖J‖ * ‖L x‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJx (directedPlaneSine_nonneg F E)) (norm_nonneg _)
    _ = _ := by ring

end OjaSubspaceTracking
