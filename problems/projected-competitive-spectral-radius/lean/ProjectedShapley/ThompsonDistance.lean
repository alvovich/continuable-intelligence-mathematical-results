import ProjectedShapley.CompactNetRate

/-! # The Thompson metric from the cone order on an action part -/

open Set

namespace ProjectedShapley

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mapGaugeSet (C : ProperCone ℝ E) (T U : E →L[ℝ] E) : Set ℝ :=
  {s | coneMapBound C s T U}

noncomputable def mapGauge (C : ProperCone ℝ E) (T U : E →L[ℝ] E) : ℝ :=
  sInf (mapGaugeSet C T U)

noncomputable def thompson (C : ProperCone ℝ E) (T U : E →L[ℝ] E) : ℝ :=
  max (Real.log (mapGauge C T U)) (Real.log (mapGauge C U T))

private theorem mapGaugeSet_closed (C : ProperCone ℝ E) (T U : E →L[ℝ] E) :
    IsClosed (mapGaugeSet C T U) := by
  have h : mapGaugeSet C T U =
      ⋂ x : E, ⋂ _ : x ∈ interior (C : Set E), gaugeSet C (T x) (U x) := by
    ext s
    simp [mapGaugeSet, coneMapBound, gaugeSet]
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => gaugeSet_closed C (T x) (U x)

variable (C : ProperCone ℝ E) (m : E →L[ℝ] ℝ) (hM : ∀ x ∈ C, 0 ≤ m x)
variable (x₀ : E) (hx : x₀ ∈ interior (C : Set E))
include hM hx

theorem mapGauge_spec (T U : E →L[ℝ] E) (hT : 0 < m (T x₀)) (hU : 0 < m (U x₀))
    (hne : (mapGaugeSet C T U).Nonempty) :
    (0 < mapGauge C T U) ∧ coneMapBound C (mapGauge C T U) T U ∧
      ∀ s, coneMapBound C s T U → mapGauge C T U ≤ s := by
  have lower {s : ℝ} (hs : s ∈ mapGaugeSet C T U) : m (T x₀) / m (U x₀) ≤ s :=
    gaugeSet_lower C m hM hU (hs x₀ hx)
  have hb : BddBelow (mapGaugeSet C T U) := ⟨_, fun _ hs => lower hs⟩
  have h : mapGauge C T U ∈ mapGaugeSet C T U := (mapGaugeSet_closed C T U).csInf_mem hne hb
  exact ⟨(div_pos hT hU).trans_le (lower h), h, fun s hs => csInf_le hb hs⟩

omit hx hM in
theorem mapGauge_bound_trans {T U V : E →L[ℝ] E} {s t : ℝ} (hs : 0 ≤ s)
    (h₁ : coneMapBound C s T U) (h₂ : coneMapBound C t U V) :
    coneMapBound C (s * t) T V := by
  intro x hx
  have h := C.add_mem (C.smul_mem (h₂ x hx) hs) (h₁ x hx)
  change (s * t) • V x - T x ∈ C
  have eq : (s * t) • V x - T x = s • (t • V x - U x) + (s • U x - T x) := by module
  rwa [eq]

theorem thompson_le_iff (T U : E →L[ℝ] E) (hT : 0 < m (T x₀)) (hU : 0 < m (U x₀))
    (hUi : ∀ x ∈ interior (C : Set E), U x ∈ C)
    (hTi : ∀ x ∈ interior (C : Set E), T x ∈ C)
    (h₁ : (mapGaugeSet C T U).Nonempty) (h₂ : (mapGaugeSet C U T).Nonempty) (d : ℝ) :
    thompson C T U ≤ d ↔
      coneMapBound C (Real.exp d) T U ∧ coneMapBound C (Real.exp d) U T := by
  obtain ⟨hTU, hTUb, hminTU⟩ := mapGauge_spec C m hM x₀ hx T U hT hU h₁
  obtain ⟨hUT, hUTb, hminUT⟩ := mapGauge_spec C m hM x₀ hx U T hU hT h₂
  rw [thompson, max_le_iff]
  constructor
  · intro ⟨ha, hb⟩
    have ha' := (Real.log_le_iff_le_exp hTU).mp ha
    have hb' := (Real.log_le_iff_le_exp hUT).mp hb
    refine ⟨fun x hx' => ?_, fun x hx' => ?_⟩
    · have h := C.add_mem (C.smul_mem (hUi x hx') (sub_nonneg.mpr ha')) (hTUb x hx')
      change Real.exp d • U x - T x ∈ C
      have eq : Real.exp d • U x - T x =
          (Real.exp d - mapGauge C T U) • U x + (mapGauge C T U • U x - T x) := by module
      rwa [eq]
    · have h := C.add_mem (C.smul_mem (hTi x hx') (sub_nonneg.mpr hb')) (hUTb x hx')
      change Real.exp d • T x - U x ∈ C
      have eq : Real.exp d • T x - U x =
          (Real.exp d - mapGauge C U T) • T x + (mapGauge C U T • T x - U x) := by module
      rwa [eq]
  · rintro ⟨ha, hb⟩
    exact ⟨(Real.log_le_iff_le_exp hTU).mpr (hminTU _ ha),
      (Real.log_le_iff_le_exp hUT).mpr (hminUT _ hb)⟩

/-- The canonical Thompson pseudometric on any common part of cone maps. -/
@[instance_reducible]
noncomputable def thompsonPartMetric (T : I → E →L[ℝ] E)
    (hT : ∀ i, 0 < m (T i x₀))
    (hi : ∀ i x, x ∈ interior (C : Set E) → T i x ∈ C)
    (hne : ∀ i j, (mapGaugeSet C (T i) (T j)).Nonempty) : PseudoMetricSpace I where
  dist i j := thompson C (T i) (T j)
  dist_self i := by
    have hg := mapGauge_spec C m hM x₀ hx (T i) (T i) (hT i) (hT i) (hne i i)
    have h₀ : mapGauge C (T i) (T i) ≤ 1 := hg.2.2 1 (fun x _ => by
      rw [one_smul, sub_self]
      exact C.toSubmodule.zero_mem)
    have h₁ : 1 ≤ mapGauge C (T i) (T i) := by
      have h := gaugeSet_lower C m hM (hT i)
        (show mapGauge C (T i) (T i) ∈ gaugeSet C (T i x₀) (T i x₀) from hg.2.1 x₀ hx)
      simpa only [div_self (hT i).ne'] using h
    simp only [thompson, le_antisymm h₀ h₁, Real.log_one, max_self]
  dist_comm i j := max_comm _ _
  dist_triangle i j k := by
    let d := thompson C (T i) (T j)
    let e := thompson C (T j) (T k)
    have h₁ := (thompson_le_iff C m hM x₀ hx _ _ (hT i) (hT j)
      (hi j) (hi i) (hne i j) (hne j i) d).mp le_rfl
    have h₂ := (thompson_le_iff C m hM x₀ hx _ _ (hT j) (hT k)
      (hi k) (hi j) (hne j k) (hne k j) e).mp le_rfl
    apply (thompson_le_iff C m hM x₀ hx _ _ (hT i) (hT k) (hi k) (hi i)
      (hne i k) (hne k i) (d + e)).mpr
    rw [Real.exp_add]
    exact ⟨mapGauge_bound_trans C (Real.exp_pos d).le h₁.1 h₂.1, by
      rw [mul_comm]
      exact mapGauge_bound_trans C (Real.exp_pos e).le h₂.2 h₁.2⟩

end ProjectedShapley
