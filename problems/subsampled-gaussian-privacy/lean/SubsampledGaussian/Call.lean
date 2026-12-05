import Mathlib

/-!
# Expected excess

`C(s) = E (X - s)₊` of a nonnegative integrable variable: differences are integrals of the tail,
`C` tends to `0`.
-/

set_option autoImplicit false

open MeasureTheory Filter Set

namespace SubsampledGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `E (X - s)₊`. -/
noncomputable def call (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ := ∫ x, max (X x - s) 0 ∂μ

theorem call_zero {μ : Measure Ω} {X : Ω → ℝ} (hX0 : ∀ x, 0 ≤ X x) :
    call μ X 0 = ∫ x, X x ∂μ := by
  unfold call
  simp only [sub_zero, max_eq_left (hX0 _)]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem integrable_call (hX : Integrable X μ) (s : ℝ) :
    Integrable (fun x => max (X x - s) 0) μ :=
  (hX.sub (integrable_const s)).pos_part

omit [IsProbabilityMeasure μ] in
theorem integral_lt_of_le {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ x, f x ≤ g x) (hlt : μ {x | f x < g x} ≠ 0) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf,
    integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hle x)) (hg.sub hf)]
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hlt) (measure_mono fun x hx => ?_)
  exact (sub_pos.mpr hx).ne'

/-- Parity. -/
theorem integral_put (hX : Integrable X μ) (s : ℝ) :
    ∫ x, max (1 - s * X x) 0 ∂μ
      = (∫ x, max (s * X x - 1) 0 ∂μ) + 1 - s * ∫ x, X x ∂μ := by
  have hi : Integrable (fun x => max (s * X x - 1) 0) μ :=
    ((hX.const_mul s).sub (integrable_const 1)).pos_part
  have h : ∀ x, max (1 - s * X x) 0 = max (s * X x - 1) 0 + 1 - s * X x := fun x => by
    rcases le_total (s * X x) 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [h]
  have h1 : Integrable (fun x => max (s * X x - 1) 0 + 1) μ := hi.add (integrable_const 1)
  rw [integral_sub h1 (hX.const_mul s), integral_add hi (integrable_const 1), integral_const_mul]
  simp

theorem integral_put_eq (hX : Integrable X μ) (h1 : ∫ x, X x ∂μ = 1) {s : ℝ} (hs : 0 < s) :
    ∫ x, max (1 - s * X x) 0 ∂μ = s * (call μ X (1 / s) + 1 / s - 1) := by
  have h : ∀ x, max (s * X x - 1) 0 = s * max (X x - 1 / s) 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_one_div_cancel hs.ne']
  rw [integral_put hX, h1]
  simp_rw [h]
  rw [integral_const_mul, call]
  field_simp

theorem call_sub (hX : Integrable X μ) {s t : ℝ} (hst : s ≤ t) :
    call μ X s - call μ X t = ∫ r in s..t, μ.real {x | r < X x} := by
  have hf0 : ∀ x, 0 ≤ max (X x - s) 0 - max (X x - t) 0 := fun x =>
    sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  have hi : Integrable (fun x => max (X x - s) 0 - max (X x - t) 0) μ :=
    (integrable_call hX s).sub (integrable_call hX t)
  have hlt : ∀ r, 0 < r → r < t - s → ∀ x,
      (r < max (X x - s) 0 - max (X x - t) 0 ↔ r + s < X x) := by
    intro r hr0 hr x
    rcases le_total (X x) s with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      constructor <;> intro h <;> linarith
    · rcases le_total (X x) t with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> intro h <;> linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        constructor <;> intro h <;> linarith
  have hge : ∀ r, t - s ≤ r → ∀ x, ¬ r < max (X x - s) 0 - max (X x - t) 0 := by
    intro r hr x
    rcases le_total (X x) s with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · rcases le_total (X x) t with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
  unfold call
  rw [← integral_sub (integrable_call hX s) (integrable_call hX t),
    hi.integral_eq_integral_meas_lt (Eventually.of_forall hf0)]
  have h2 : ∫ r in Ioi (0 : ℝ), μ.real {x | r < max (X x - s) 0 - max (X x - t) 0}
      = ∫ r in Ioo 0 (t - s), μ.real {x | r < max (X x - s) 0 - max (X x - t) 0} := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r hr => hr.1) fun r hr => ?_
    have hr' : t - s ≤ r := by
      by_contra hcon
      exact hr.2 ⟨hr.1, not_le.mp hcon⟩
    have he : {x | r < max (X x - s) 0 - max (X x - t) 0} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hge r hr' x hx
    rw [he, measureReal_empty]
  have h3 : ∫ r in Ioo 0 (t - s), μ.real {x | r < max (X x - s) 0 - max (X x - t) 0}
      = ∫ r in Ioo 0 (t - s), μ.real {x | r + s < X x} := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    congr 1
    ext x
    exact hlt r hr.1 hr.2 x
  rw [h2, h3, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t - s),
    intervalIntegral.integral_comp_add_right (fun r => μ.real {x | r < X x}) s, zero_add,
    sub_add_cancel]

theorem antitone_tail : Antitone fun r => μ.real {x | r < X x} := fun _ _ h =>
  measureReal_mono fun _ hx => lt_of_le_of_lt h hx

theorem real_lt_eq (hXm : Measurable X) (r : ℝ) :
    μ.real {x | r < X x} = 1 - μ.real {x | X x ≤ r} := by
  have h := probReal_compl_eq_one_sub (μ := μ) (measurableSet_le hXm (measurable_const (a := r)))
  rw [← h]
  congr 1
  ext x
  simp

/-- `C(s) → 0`. -/
theorem tendsto_call (hX : Integrable X μ) (hX0 : ∀ x, 0 ≤ X x) :
    Tendsto (call μ X) atTop (nhds 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun s x => max (X x - s) 0) (f := fun _ => 0) X
    (Eventually.of_forall fun s => (integrable_call hX s).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (hX0 x))
    hX
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (X x)] with s hs
      rw [max_eq_right (by linarith)])
  simp only [integral_zero] at h
  exact h

/-- `C` is `1`-Lipschitz, hence continuous. -/
theorem continuous_call (hX : Integrable X μ) : Continuous (call μ X) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, call, call,
    ← integral_sub (integrable_call hX s) (integrable_call hX t)]
  have hb : ∀ᵐ x ∂μ, ‖max (X x - s) 0 - max (X x - t) 0‖ ≤ |s - t| := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show X x - s - (X x - t) = -(s - t) by ring, abs_neg]
  have h := norm_integral_le_of_norm_le_const hb
  simpa using h

end SubsampledGaussian
