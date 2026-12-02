import ProjectedShapley.CompactConeDistance
import ProjectedShapley.Eigenfunction

/-! # Cone preservation implies the full reward-and-continuation comparison -/

open Set
open scoped Topology BoundedContinuousFunction

namespace ProjectedShapley

variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ) (hmass : ∀ z ∈ C, 0 ≤ mass z)
include hmass

theorem coneGauge_smul_first {x y : E} (hy : y ∈ interior (C : Set E))
    (hmy : 0 < mass y) {a : ℝ} (ha : 0 < a) :
    coneGauge C (a • x) y = a * coneGauge C x y := by
  apply le_antisymm
  · apply coneGauge_le C mass hmass hmy
    change (a * coneGauge C x y) • y - a • x ∈ C
    rw [mul_smul, ← smul_sub]
    exact C.smul_mem (coneGauge_mem C mass hmass hy hmy) ha.le
  · apply (le_div_iff₀' ha).mp
    apply coneGauge_le C mass hmass hmy
    change (coneGauge C (a • x) y / a) • y - x ∈ C
    have hc := C.smul_mem (coneGauge_mem C mass hmass (x := a • x) hy hmy) (inv_nonneg.mpr ha.le)
    change a⁻¹ • (coneGauge C (a • x) y • y - a • x) ∈ C at hc
    rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, ← div_eq_inv_mul] at hc

theorem coneFunk_smul_first {x y : E} (hy : y ∈ interior (C : Set E))
    (hmx : 0 < mass x) (hmy : 0 < mass y) {a : ℝ} (ha : 0 < a) :
    coneFunk C (a • x) y = Real.log a + coneFunk C x y := by
  unfold coneFunk
  rw [coneGauge_smul_first C mass hmass hy hmy ha,
    Real.log_mul ha.ne' (coneGauge_pos C mass hmass hy hmx hmy).ne']

theorem cone_normalized_comparison (T : E →L[ℝ] E) (hT : ∀ z ∈ C, T z ∈ C)
    {x y tx ty : E} (hy : y ∈ interior (C : Set E))
    (hty : ty ∈ interior (C : Set E))
    (hx : mass x = 1) (hmY : mass y = 1)
    (htx : mass tx = 1) (hmty : mass ty = 1)
    (hposx : 0 < mass (T x)) (hposy : 0 < mass (T y))
    (hTx : T x = mass (T x) • tx) (hTy : T y = mass (T y) • ty) :
    Real.log (mass (T x)) - Real.log (mass (T y)) + coneFunk C tx ty ≤ coneFunk C x y := by
  have hmY' : 0 < mass y := hmY ▸ zero_lt_one
  have hmty' : 0 < mass ty := hmty ▸ zero_lt_one
  have hk : 0 < coneGauge C x y :=
    coneGauge_pos C mass hmass hy (hx ▸ zero_lt_one) hmY'
  have hj : 0 < coneGauge C tx ty :=
    coneGauge_pos C mass hmass hty (htx ▸ zero_lt_one) hmty'
  have hol := hT _ (coneGauge_mem C mass hmass (x := x) hy hmY')
  change T (coneGauge C x y • y - x) ∈ C at hol
  rw [map_sub, map_smul, hTy, hTx, smul_smul] at hol
  have hs := C.smul_mem hol (inv_nonneg.mpr hposx.le)
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hposx.ne', one_smul] at hs
  have hit : coneGauge C tx ty ≤ (coneGauge C x y * mass (T y)) / mass (T x) := by
    apply coneGauge_le C mass hmass hmty'
    change ((coneGauge C x y * mass (T y)) / mass (T x)) • ty - tx ∈ C
    simpa only [div_eq_inv_mul] using hs
  have hm := Real.log_le_log hj hit
  rw [Real.log_div (mul_ne_zero hk.ne' hposy.ne') hposx.ne',
    Real.log_mul hk.ne' hposy.ne'] at hm
  unfold coneFunk
  linarith

theorem mass_pos_on_interior (x₀ : E) (hx₀ : mass x₀ = 1)
    {x : E} (hx : x ∈ interior (C : Set E)) : 0 < mass x := by
  have h₀ := hmass x (interior_subset hx)
  by_contra! h
  have hm : mass x = 0 := le_antisymm h h₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ := r / (2 * (1 + ‖x₀‖))
  have hden : 0 < 2 * (1 + ‖x₀‖) := by positivity
  have hδ : 0 < δ := div_pos hr hden
  have hdist : δ * ‖x₀‖ < r := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [norm_nonneg x₀])
  have hneg : x - δ • x₀ ∈ C := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show x - δ • x₀ - x = -(δ • x₀) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact hdist)
  have h := hmass _ hneg
  rw [map_sub, hm, map_smul, smul_eq_mul, hx₀, mul_one, zero_sub] at h
  exact hδ.not_ge (neg_nonneg.mp h)

end ProjectedShapley
