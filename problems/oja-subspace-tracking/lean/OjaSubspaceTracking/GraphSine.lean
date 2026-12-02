import OjaSubspaceTracking.PlaneAngle
import Mathlib.Analysis.Normed.Operator.NNNorm

namespace OjaSubspaceTracking

open WithLp Set Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

def physicalSine (z : ℝ) : ℝ := z / Real.sqrt (1 + z ^ 2)

theorem physicalSine_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ physicalSine z :=
  div_nonneg hz (Real.sqrt_nonneg _)

theorem physicalSine_sq (z : ℝ) : physicalSine z ^ 2 = z ^ 2 / (1 + z ^ 2) := by
  rw [physicalSine, div_pow, Real.sq_sqrt (by positivity)]

theorem physicalSine_strictMono : StrictMonoOn physicalSine (Ici 0) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := mem_Ici.mp hx
  have hy₀ : 0 ≤ y := mem_Ici.mp hy
  have h : physicalSine x ^ 2 < physicalSine y ^ 2 := by
    rw [physicalSine_sq, physicalSine_sq, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_lt_sq' (by linarith : -y < x) hxy]
  nlinarith [physicalSine_nonneg hx₀, physicalSine_nonneg hy₀]

theorem physicalSine_lt_one (z : ℝ) : physicalSine z < 1 := by
  have h : physicalSine z ^ 2 < 1 := by
    rw [physicalSine_sq, div_lt_one (by positivity)]
    linarith
  nlinarith

/-- The horizontal coordinate plane. -/
def firstCoordinatePlane : Set (WithLp 2 (E × F)) :=
  range (fun x : E ↦ toLp 2 (x, (0 : F)))

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem distance_firstCoordinatePlane (x : E) (y : F) :
    Metric.infDist (toLp 2 (x, y)) (firstCoordinatePlane : Set (WithLp 2 (E × F))) = ‖y‖ := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := toLp 2 (x, y))
      (s := (firstCoordinatePlane : Set (WithLp 2 (E × F)))) (mem_range_self x)
    rw [dist_eq_norm] at h
    have he : toLp 2 (x, y) - toLp 2 (x, (0 : F)) = toLp 2 ((0 : E), y) := by
      apply (WithLp.equiv _ _).injective
      change (x - x, y - 0) = (0, y)
      simp
    rwa [he, WithLp.norm_toLp_snd] at h
  · have hn : (firstCoordinatePlane : Set (WithLp 2 (E × F))).Nonempty :=
      ⟨toLp 2 ((0 : E), (0 : F)), ⟨0, rfl⟩⟩
    apply (Metric.le_infDist hn).mpr
    rintro p ⟨z, rfl⟩
    rw [dist_eq_norm]
    have h := WithLp.norm_snd_le E (toLp 2 (x, y) - toLp 2 (z, (0 : F)))
    change ‖y - 0‖ ≤ _ at h
    simpa only [sub_zero] using h

private theorem graph_point_sine (Z : E →L[ℂ] F) {x : E} (hx : x ≠ 0) :
    Metric.infDist (toLp 2 (x, Z x)) (firstCoordinatePlane : Set (WithLp 2 (E × F))) /
      ‖(toLp 2 (x, Z x) : WithLp 2 (E × F))‖ = physicalSine (‖Z x‖ / ‖x‖) := by
  have hx₀ := norm_pos_iff.mpr hx
  have hS : ‖(toLp 2 (x, Z x) : WithLp 2 (E × F))‖ =
      Real.sqrt (‖x‖ ^ 2 + ‖Z x‖ ^ 2) := by
    have hn := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (x, Z x))
    change ‖(toLp 2 (x, Z x) : WithLp 2 (E × F))‖ ^ 2 = ‖x‖ ^ 2 + ‖Z x‖ ^ 2 at hn
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [distance_firstCoordinatePlane, hS, physicalSine]
  have h : 1 + (‖Z x‖ / ‖x‖) ^ 2 = (‖x‖ ^ 2 + ‖Z x‖ ^ 2) / ‖x‖ ^ 2 := by
    field_simp
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- Exact largest graph angle against the horizontal plane, in Euclidean product norm. -/
theorem graph_directed_sine_exact (Z : E →L[ℂ] F) :
    directedPlaneSine (range (fun x : E ↦ toLp 2 (x, Z x)))
      (firstCoordinatePlane : Set (WithLp 2 (E × F))) = physicalSine ‖Z‖ := by
  let S : Set ℝ := {v | ∃ w ∈ range (fun x : E ↦ toLp 2 (x, Z x)), w ≠ 0 ∧
    v = Metric.infDist w (firstCoordinatePlane : Set (WithLp 2 (E × F))) / ‖w‖}
  have hS (z : ℝ) (hz : z ∈ S) : z ≤ physicalSine ‖Z‖ := by
    obtain ⟨_, ⟨x, rfl⟩, hw, rfl⟩ := hz
    have hx : x ≠ 0 := fun he ↦ hw (by simp [he])
    have hnorm : ‖Z x‖ / ‖x‖ ≤ ‖Z‖ := Z.ratio_le_opNorm x
    rw [graph_point_sine Z hx]
    exact physicalSine_strictMono.monotoneOn (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _) hnorm
  have hSb : BddAbove S := ⟨_, hS⟩
  change sSup S = _
  obtain he | hn := Set.eq_empty_or_nonempty S
  · have hx (x : E) : x = 0 := by
      by_contra h
      have hv : (toLp 2 (x, Z x) : WithLp 2 (E × F)) ≠ 0 := by
        intro hzero
        exact h (congrArg WithLp.fst hzero)
      have hm : physicalSine (‖Z x‖ / ‖x‖) ∈ S := ⟨_, mem_range_self x, hv,
        (graph_point_sine Z h).symm⟩
      rwa [he] at hm
    have hz : Z = 0 := ContinuousLinearMap.ext fun x ↦ by simp [hx x]
    rw [he, Real.sSup_empty, hz]
    simp [physicalSine]
  apply le_antisymm (csSup_le hn hS)
  by_contra h
  have hg : sSup S < physicalSine ‖Z‖ := lt_of_not_ge h
  have hc : Continuous physicalSine := by
    unfold physicalSine
    exact continuous_id.div (Real.continuous_sqrt.comp (by fun_prop))
      (fun x ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)))
  have hm := hc.continuousAt.eventually (Ioi_mem_nhds hg)
  obtain ⟨q, hq, hq₀⟩ := Metric.mem_nhds_iff.mp hm
  have hZ₀ : 0 < ‖Z‖ := by
    by_contra! hZ
    rw [le_antisymm hZ (norm_nonneg _)] at hg
    have hge : 0 ≤ sSup S := by
      obtain ⟨v, hv⟩ := hn
      refine (show 0 ≤ v from ?_).trans (le_csSup hSb hv)
      obtain ⟨w, _, _, rfl⟩ := hv
      exact div_nonneg Metric.infDist_nonneg (norm_nonneg _)
    simp [physicalSine] at hg
    linarith
  let a := max 0 (‖Z‖ - q / 2)
  have ha : 0 ≤ a := le_max_left _ _
  have hat : a < ‖Z‖ := max_lt hZ₀ (by linarith)
  have hab : a ∈ Metric.ball ‖Z‖ q := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hat)]
    have has : ‖Z‖ - q / 2 ≤ a := le_max_right _ _
    linarith
  have has : sSup S < physicalSine a := hq₀ hab
  obtain ⟨x, hop⟩ := Z.exists_mul_lt_of_lt_opNorm ha hat
  have hx₀ : x ≠ 0 := by
    intro he
    simp [he] at hop
  have hsine : physicalSine a < physicalSine (‖Z x‖ / ‖x‖) :=
    physicalSine_strictMono ha (div_nonneg (norm_nonneg _) (norm_nonneg _))
      ((lt_div_iff₀ (norm_pos_iff.mpr hx₀)).mpr hop)
  have hv : (toLp 2 (x, Z x) : WithLp 2 (E × F)) ≠ 0 := by
    intro hzero
    exact hx₀ (congrArg WithLp.fst hzero)
  have ple := le_csSup hSb
    (show physicalSine (‖Z x‖ / ‖x‖) ∈ S from ⟨_, mem_range_self x, hv,
      (graph_point_sine Z hx₀).symm⟩)
  exact (has.trans hsine).not_ge ple

end

end OjaSubspaceTracking
