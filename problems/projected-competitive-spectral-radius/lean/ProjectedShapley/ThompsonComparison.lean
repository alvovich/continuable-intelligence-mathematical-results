import ProjectedShapley.ConeFiniteRate

/-! # Bounds under the literal Thompson order inequalities -/

open Set

namespace ProjectedShapley

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coneMapBound (C : ProperCone ℝ E) (s : ℝ) (T U : E →L[ℝ] E) : Prop :=
  ∀ x ∈ interior (C : Set E), s • U x - T x ∈ C

theorem coneMapBound_comp (C : ProperCone ℝ E) {A A' B B' : E →L[ℝ] E} {s t : ℝ}
    (hs : 0 ≤ s) (ha : coneMapBound C s A A') (hb : coneMapBound C t B B')
    (ha' : ∀ x ∈ interior (C : Set E), A' x ∈ interior (C : Set E))
    (hB : ∀ x ∈ C, B x ∈ C) :
    coneMapBound C (s * t) (B.comp A) (B'.comp A') := by
  intro x hx
  have p := hB _ (ha x hx)
  rw [map_sub, map_smul] at p
  have q := C.smul_mem (hb (A' x) (ha' x hx)) hs
  rw [smul_sub, smul_smul] at q
  have h := C.add_mem q p
  change (s * t) • B' (A' x) - B (A x) ∈ C
  have e : (s * t) • B' (A' x) - B (A x) =
      ((s * t) • B' (A' x) - s • B (A' x)) + (s • B (A' x) - B (A x)) := by module
  rwa [e]

theorem coneValue_of_dominated_successors
    (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ) (hmass : ∀ z ∈ C, 0 ≤ mass z)
    {X : Set E} (v : X → ℝ) (hV : ∀ x y : X, v x - v y ≤ coneFunk C x.val y.val)
    {x y : X} (hy : y.val ∈ interior (C : Set E)) (hmx : mass x.val = 1)
    (hmy : mass y.val = 1) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hdom : s • (b • y.val) - a • x.val ∈ C) :
    Real.log a + v x ≤ Real.log b + v y + Real.log s := by
  have h := C.smul_mem hdom (inv_nonneg.mpr ha.le)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  have hbound : coneGauge C x.val y.val ≤ s * b / a := by
    apply coneGauge_le C mass hmass (hmy ▸ zero_lt_one)
    change (s * b / a) • y.val - x.val ∈ C
    simpa only [div_eq_inv_mul, mul_assoc] using h
  have hg := coneGauge_pos C mass hmass hy (hmx ▸ zero_lt_one) (hmy ▸ zero_lt_one)
  have hc := Real.log_le_log hg hbound
  rw [Real.log_div (mul_ne_zero hs.ne' hb.ne') ha.ne', Real.log_mul hs.ne' hb.ne'] at hc
  have hv := hV x y
  unfold coneFunk at hv
  linarith

end ProjectedShapley
