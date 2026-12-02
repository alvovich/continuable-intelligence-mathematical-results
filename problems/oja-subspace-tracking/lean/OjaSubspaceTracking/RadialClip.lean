import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.Lipschitz

namespace OjaSubspaceTracking

open NormedSpace
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto a centered closed ball. -/
def radialClip (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else R • normalize x

theorem radialClip_eq_self {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    radialClip R x = x := if_pos hx

theorem norm_radialClip_le {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖radialClip R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · simp [radialClip, hx]
  · have hn : x ≠ 0 := by intro h; exact hx (by simpa [h])
    simp [radialClip, hx, norm_smul, Real.norm_of_nonneg hR, norm_normalize hn]

private theorem normal_dist_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  let ny := normalize y
  have hn : ‖ny‖ = 1 := norm_normalize hy
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : normalize x - ny = ‖x‖⁻¹ • (x - y + (‖y‖ - ‖x‖) • ny) := by
    calc
      _ = ‖x‖⁻¹ • x - ‖x‖⁻¹ • (‖x‖ • ny) := by
        rw [NormedSpace.normalize, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
      _ = _ := by
        rw [← smul_sub, sub_smul, show ‖y‖ • ny = y from norm_smul_normalize y]
        congr 1
        abel
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hp.le)).trans
  rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
  have h := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  calc
    _ ≤ ‖x‖⁻¹ * (‖x - y‖ + ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (inv_nonneg.mpr hp.le)
    _ = _ := by ring

private theorem radialClip_outer_inner {R : ℝ} (hR : 0 ≤ R) {x y : E}
    (hx : R < ‖x‖) (hy : ‖y‖ ≤ R) :
    ‖radialClip R x - radialClip R y‖ ≤ 2 * ‖x - y‖ := by
  have hpos := hR.trans_lt hx
  have hn : ‖normalize x‖ = 1 := norm_normalize (norm_pos_iff.mp hpos)
  have heq : R • normalize x - x = (R - ‖x‖) • normalize x := by
    rw [sub_smul, norm_smul_normalize]
  rw [radialClip, if_neg hx.not_ge, radialClip_eq_self hy]
  have h := norm_sub_le_norm_sub_add_norm_sub (R • normalize x) x y
  rw [heq, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hx.le), hn, mul_one] at h
  linarith [norm_sub_norm_le x y]

/-- Radial clipping is globally 2-Lipschitz in the same norm used for the trajectory. -/
theorem radialClip_lipschitz {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 2 (radialClip (E := E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R
    · rw [radialClip_eq_self hx, radialClip_eq_self hy]
      linarith [norm_nonneg (x - y)]
    · simpa only [norm_sub_rev] using radialClip_outer_inner hR (lt_of_not_ge hy) hx
  · by_cases hy : ‖y‖ ≤ R
    · exact radialClip_outer_inner hR (lt_of_not_ge hx) hy
    · have hx' := hR.trans_lt (lt_of_not_ge hx)
      have hy' := hR.trans_lt (lt_of_not_ge hy)
      rw [radialClip, radialClip, if_neg hx, if_neg hy, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hR]
      apply (mul_le_mul_of_nonneg_left
        (normal_dist_le (norm_pos_iff.mp hx') (norm_pos_iff.mp hy')) hR).trans
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hx').mpr
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hx) (norm_nonneg (x - y))]

end

end OjaSubspaceTracking
