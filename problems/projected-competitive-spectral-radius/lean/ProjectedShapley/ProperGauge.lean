import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Module

/-! # The directed order gauge on the actual cone -/

open Set Filter Metric
open scoped Topology

namespace ProjectedShapley

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gaugeSet (C : ProperCone ℝ E) (x y : E) : Set ℝ :=
  {t | t • y - x ∈ C}

noncomputable def coneGauge (C : ProperCone ℝ E) (x y : E) : ℝ :=
  sInf (gaugeSet C x y)

noncomputable def coneFunk (C : ProperCone ℝ E) (x y : E) : ℝ :=
  Real.log (coneGauge C x y)

theorem gaugeSet_closed (C : ProperCone ℝ E) (x y : E) :
    IsClosed (gaugeSet C x y) :=
  C.isClosed.preimage ((continuous_id.smul continuous_const).sub continuous_const)

theorem gaugeSet_nonempty (C : ProperCone ℝ E) (x : E) {y : E}
    (hy : y ∈ interior (C : Set E)) : (gaugeSet C x y).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let a : ℝ := 1 + ‖x‖ / r
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : ‖x‖ < a * r := by
    dsimp [a]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    linarith
  have hmem : y - a⁻¹ • x ∈ (C : Set E) := hball (by
    rw [mem_ball, dist_eq_norm]
    have he : y - a⁻¹ • x - y = -(a⁻¹ • x) := by module
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
    exact (div_lt_iff₀ ha).mpr (by simpa only [mul_comm r a] using hn))
  refine ⟨a, ?_⟩
  change a • y - x ∈ C
  have h := C.smul_mem hmem ha.le
  simpa only [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using h

variable (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ) (hmass : ∀ z ∈ C, 0 ≤ mass z)
include hmass

theorem gaugeSet_lower {x y : E} (hy : 0 < mass y) {t : ℝ} (ht : t ∈ gaugeSet C x y) :
    mass x / mass y ≤ t := by
  have h := hmass _ ht
  rw [map_sub, map_smul, smul_eq_mul] at h
  apply (div_le_iff₀ hy).mpr
  linarith

theorem coneGauge_mem {x y : E} (hy : y ∈ interior (C : Set E)) (hmy : 0 < mass y) :
    coneGauge C x y ∈ gaugeSet C x y :=
  (gaugeSet_closed C x y).csInf_mem (gaugeSet_nonempty C x hy)
    ⟨mass x / mass y, fun _ ht => gaugeSet_lower C mass hmass hmy ht⟩

theorem coneGauge_pos {x y : E} (hy : y ∈ interior (C : Set E))
    (hmx : 0 < mass x) (hmy : 0 < mass y) : 0 < coneGauge C x y :=
  (div_pos hmx hmy).trans_le
    (gaugeSet_lower C mass hmass hmy (coneGauge_mem C mass hmass hy hmy))

theorem coneGauge_le {x y : E} (hmy : 0 < mass y) {t : ℝ} (ht : t ∈ gaugeSet C x y) :
    coneGauge C x y ≤ t :=
  csInf_le ⟨mass x / mass y, fun _ ht => gaugeSet_lower C mass hmass hmy ht⟩ ht

theorem coneGauge_diag {x : E} (hx : x ∈ interior (C : Set E))
    (hmx : 0 < mass x) : coneGauge C x x = 1 := by
  apply le_antisymm
  · apply coneGauge_le C mass hmass hmx
    change (1 : ℝ) • x - x ∈ C
    rw [one_smul, sub_self]
    exact C.toSubmodule.zero_mem
  · simpa only [div_self hmx.ne'] using
      gaugeSet_lower C mass hmass (x := x) hmx (coneGauge_mem C mass hmass hx hmx)

theorem coneGauge_mul_bound {x y z : E}
    (hy : y ∈ interior (C : Set E)) (hz : z ∈ interior (C : Set E))
    (hmx : 0 < mass x) (hmy : 0 < mass y) (hmz : 0 < mass z) :
    coneGauge C x z ≤ coneGauge C x y * coneGauge C y z := by
  let a := coneGauge C x y
  let b := coneGauge C y z
  have ha : 0 < a := coneGauge_pos C mass hmass hy hmx hmy
  have hx : a • y - x ∈ C := coneGauge_mem C mass hmass hy hmy
  have hyz : b • z - y ∈ C := coneGauge_mem C mass hmass hz hmz
  apply coneGauge_le C mass hmass hmz
  change (a * b) • z - x ∈ C
  have he : (a * b) • z - x = (a • y - x) + a • (b • z - y) := by module
  rw [he]
  exact C.add_mem hx (C.smul_mem hyz ha.le)

theorem coneFunk_triangle {x y z : E}
    (hy : y ∈ interior (C : Set E)) (hz : z ∈ interior (C : Set E))
    (hmx : 0 < mass x) (hmy : 0 < mass y) (hmz : 0 < mass z) :
    coneFunk C x z ≤ coneFunk C x y + coneFunk C y z := by
  have ha := coneGauge_pos C mass hmass hy hmx hmy
  have hb := coneGauge_pos C mass hmass hz hmy hmz
  rw [coneFunk, coneFunk, coneFunk, ← Real.log_mul ha.ne' hb.ne']
  exact Real.log_le_log (coneGauge_pos C mass hmass hz hmx hmz)
    (coneGauge_mul_bound C mass hmass hy hz hmx hmy hmz)

theorem coneFunk_nonneg_of_normalized {x y : E} (hy : y ∈ interior (C : Set E))
    (hx : mass x = 1) (hny : mass y = 1) : 0 ≤ coneFunk C x y := by
  have hmy : 0 < mass y := by rw [hny]; exact zero_lt_one
  have h := gaugeSet_lower C mass hmass (x := x) hmy (coneGauge_mem C mass hmass hy hmy)
  rw [hx, hny, div_one] at h
  exact Real.log_nonneg h

end ProjectedShapley
