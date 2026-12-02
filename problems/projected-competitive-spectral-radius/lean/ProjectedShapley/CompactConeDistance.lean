import ProjectedShapley.ProperGauge

/-! # Continuity of the literal Funk distance on the normalized compact section -/

open Set Metric
open scoped Topology NNReal

namespace ProjectedShapley

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ) (hmass : ∀ z ∈ C, 0 ≤ mass z)
include hmass

theorem coneFunk_le_of_ball {x y : E} (hx : mass x = 1) (hy : mass y = 1)
    {r : ℝ} (hr : 0 < r) (hball : ball y r ⊆ (C : Set E)) :
    coneFunk C x y ≤ 2 / r * ‖x - y‖ := by
  have hiy : y ∈ interior (C : Set E) :=
    mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, hball⟩)
  have hmx : 0 < mass x := hx ▸ zero_lt_one
  have hmy : 0 < mass y := hy ▸ zero_lt_one
  by_cases he : x = y
  · subst x
    simp only [coneFunk, coneGauge_diag C mass hmass hiy hmy, Real.log_one, sub_self,
      norm_zero, mul_zero, le_refl]
  have hz : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let a : ℝ := 2 / r * ‖x - y‖
  have ha : 0 < a := mul_pos (div_pos (by norm_num) hr) hz
  have haR : a * r = 2 * ‖x - y‖ := by
    dsimp [a]
    rw [mul_right_comm, div_mul_cancel₀ _ hr.ne']
  have hdir : y - a⁻¹ • (x - y) ∈ (C : Set E) := hball (by
    rw [mem_ball, dist_eq_norm]
    have h : y - a⁻¹ • (x - y) - y = -(a⁻¹ • (x - y)) := by module
    rw [h, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
    apply (div_lt_iff₀ ha).mpr
    rw [mul_comm r, haR]
    linarith)
  have hscaled := C.smul_mem hdir ha.le
  rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at hscaled
  have hb : coneGauge C x y ≤ 1 + a := by
    apply coneGauge_le C mass hmass hmy
    change ((1 + a) : ℝ) • y - x ∈ C
    have eq : ((1 + a) : ℝ) • y - x = a • y - (x - y) := by module
    rwa [eq]
  have hlog := Real.log_le_sub_one_of_pos (coneGauge_pos C mass hmass hiy hmx hmy)
  change Real.log (coneGauge C x y) ≤ a
  linarith

theorem continuous_coneFunk_on_compact
    (X : Set E) (hX : IsCompact X) (hx : ∀ x ∈ X, x ∈ interior (C : Set E))
    (hn : ∀ x ∈ X, mass x = 1) :
    Continuous (fun p : X × X => coneFunk C p.1.val p.2.val) := by
  obtain ⟨r, hr, hrX⟩ := hX.exists_thickening_subset_open isOpen_interior hx
  have hball (y : X) : ball y.val r ⊆ (C : Set E) := by
    intro z hz
    apply interior_subset (hrX _)
    exact mem_thickening_iff.mpr ⟨y.val, y.property, hz⟩
  have hnpos (y : X) : 0 < mass y.val := hn y.val y.property ▸ zero_lt_one
  have tri (x y z : X) : coneFunk C x.val z.val ≤
      coneFunk C x.val y.val + coneFunk C y.val z.val :=
    coneFunk_triangle C mass hmass (hx y.val y.property) (hx z.val z.property)
      (hnpos x) (hnpos y) (hnpos z)
  have hbnd (x y : X) : coneFunk C x.val y.val ≤ (2 / r) * dist x y := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact coneFunk_le_of_ball C mass hmass (hn x.val x.property) (hn y.val y.property) hr (hball y)
  let k : ℝ≥0 := ⟨4 / r, div_nonneg (by norm_num) hr.le⟩
  apply (show LipschitzWith k (fun p : X × X => coneFunk C p.1.val p.2.val) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rw [Real.dist_eq, Prod.dist_eq]
  apply abs_sub_le_iff.mpr
  have hk : 0 ≤ (2 : ℝ) / r := div_nonneg (by norm_num) hr.le
  have hLeft := mul_le_mul_of_nonneg_left (le_max_left (dist x x') (dist y y')) hk
  have hRight := mul_le_mul_of_nonneg_left (le_max_right (dist x x') (dist y y')) hk
  let D := max (dist x x') (dist y y')
  have hscale : 4 / r * D = 2 / r * D + 2 / r * D := by ring
  constructor
  · change coneFunk C x.val y.val - coneFunk C x'.val y'.val ≤ 4 / r * D
    rw [hscale]
    have hy' := hbnd y' y
    rw [dist_comm y' y] at hy'
    change (2 / r) * dist x x' ≤ 2 / r * D at hLeft
    change (2 / r) * dist y y' ≤ 2 / r * D at hRight
    linarith [tri x x' y, tri x' y' y, hbnd x x']
  · change coneFunk C x'.val y'.val - coneFunk C x.val y.val ≤ 4 / r * D
    rw [hscale]
    have hx' := hbnd x' x
    rw [dist_comm x' x] at hx'
    change (2 / r) * dist x x' ≤ 2 / r * D at hLeft
    change (2 / r) * dist y y' ≤ 2 / r * D at hRight
    linarith [tri x' x y', tri x y y', hbnd y y']

end ProjectedShapley
