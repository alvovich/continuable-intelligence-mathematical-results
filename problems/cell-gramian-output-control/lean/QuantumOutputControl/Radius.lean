import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace QuantumOutputControl

variable {U Y : Type*} [NormedAddCommGroup Y]

/-- The feedback used to find a perturbation reaching the prescribed output. -/
def correction (F : U → Y) (R : Y → U) (y z : Y) : Y :=
  y - (F (R z) - z)

theorem correction_self_map [NormedAddCommGroup U]
    (F : U → Y) (R : Y → U) (C w r : ℝ)
    (hC : 0 ≤ C) (hw : 0 < w) (hr : 0 ≤ r)
    (hR : ∀ z, ‖R z‖ ^ 2 ≤ ‖z‖ ^ 2 / w)
    (hF : ∀ z, ‖F (R z) - z‖ ≤ C * ‖R z‖ ^ 2)
    {y z : Y} (hy : ‖y‖ ≤ r - C * r ^ 2 / w) (hz : ‖z‖ ≤ r) :
    ‖correction F R y z‖ ≤ r := by
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [norm_nonneg z, mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hr (norm_nonneg z))]
  have hbound : C * ‖R z‖ ^ 2 ≤ C * r ^ 2 / w := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hR z).trans (div_le_div_of_nonneg_right hz2 hw.le)) hC
  calc
    ‖correction F R y z‖ ≤ ‖y‖ + ‖F (R z) - z‖ := norm_sub_le _ _
    _ ≤ r := by linarith [hF z]

theorem endpoint_of_fixed_point (F : U → Y) (R : Y → U) (y z : Y)
    (h : correction F R y z = z) : F (R z) = y := by
  unfold correction at h
  apply sub_eq_zero.mp
  calc
    F (R z) - y = z - (y - (F (R z) - z)) := by abel
    _ = 0 := by rw [h, sub_self]

/-- A separate fixed-point hypothesis allows the theorem to use the real Brouwer theorem. -/
theorem reachable_of_ball_fixed_point [NormedAddCommGroup U]
    (F : U → Y) (R : Y → U) (C w r : ℝ)
    (hC : 0 ≤ C) (hw : 0 < w) (hr : 0 ≤ r)
    (hR : ∀ z, ‖R z‖ ^ 2 ≤ ‖z‖ ^ 2 / w)
    (hF : ∀ z, ‖F (R z) - z‖ ≤ C * ‖R z‖ ^ 2)
    (hB : ∀ g : Y → Y, Continuous g → (∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ r) →
      ∃ z, ‖z‖ ≤ r ∧ g z = z)
    (hcont : Continuous (F ∘ R))
    (y : Y) (hy : ‖y‖ ≤ r - C * r ^ 2 / w) :
    ∃ z, ‖z‖ ≤ r ∧ F (R z) = y := by
  have hc : Continuous (correction F R y) :=
    continuous_const.sub (hcont.sub continuous_id)
  obtain ⟨z, hz, hfix⟩ := hB _ hc (fun _ hz =>
    correction_self_map F R C w r hC hw hr hR hF hy hz)
  exact ⟨z, hz, endpoint_of_fixed_point F R y z hfix⟩

theorem clipping_radius_optimal {C w cap r : ℝ}
    (hC : 0 < C) (hw : 0 < w) (hrcap : r ≤ cap) :
    let s := min cap (w / (2 * C))
    r - C * r ^ 2 / w ≤ s - C * s ^ 2 / w := by
  dsimp
  have hden : 0 < 2 * C := by positivity
  by_cases h : cap ≤ w / (2 * C)
  · rw [min_eq_left h]
    have hh := (le_div_iff₀ hden).mp h
    have hdiff : 0 ≤ (cap - r) * (w - C * (cap + r)) := by
      apply mul_nonneg (sub_nonneg.mpr hrcap)
      nlinarith [mul_le_mul_of_nonneg_left hrcap hC.le]
    apply le_of_mul_le_mul_right _ hw
    calc
      (r - C * r ^ 2 / w) * w = r * w - C * r ^ 2 := by field_simp
      _ ≤ cap * w - C * cap ^ 2 := by nlinarith only [hdiff]
      _ = (cap - C * cap ^ 2 / w) * w := by field_simp
  · rw [min_eq_right (le_of_not_ge h)]
    have heq : (w / (2 * C)) * (2 * C) = w := div_mul_cancel₀ _ hden.ne'
    have hdiff : 0 ≤ C * (w / (2 * C) - r) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hw
    calc
      (r - C * r ^ 2 / w) * w = r * w - C * r ^ 2 := by field_simp
      _ ≤ (w / (2 * C)) * w - C * (w / (2 * C)) ^ 2 := by
        nlinarith only [hdiff, congrArg (fun x : ℝ => (w / (2 * C) - r) * x) heq]
      _ = (w / (2 * C) - C * (w / (2 * C)) ^ 2 / w) * w := by field_simp

end QuantumOutputControl
