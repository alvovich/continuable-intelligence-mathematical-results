import PassiveProjectionProducts.Net
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual

open Filter Topology InnerProductSpace

namespace PassiveProjectionProducts

abbrev H := EuclideanSpace ℂ (Fin 2)

noncomputable def unitVector (a : ℝ) : H :=
  WithLp.toLp 2 ![(Real.cos a : ℂ), (Real.sin a : ℂ)]

theorem inner_unitVector (a b : ℝ) :
    inner ℂ (unitVector a) (unitVector b) = (Real.cos (a - b) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [unitVector, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, Complex.conj_ofReal]
  have he : Real.cos b * Real.cos a + Real.sin b * Real.sin a = Real.cos (a - b) := by
    rw [Real.cos_sub, mul_comm (Real.cos b), mul_comm (Real.sin b)]
  exact_mod_cast he

theorem norm_unitVector (a : ℝ) : ‖unitVector a‖ = 1 := by
  have h := inner_unitVector a a
  rw [sub_self, Real.cos_zero, Complex.ofReal_one] at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  simp

theorem continuous_unitVector : Continuous unitVector := by
  unfold unitVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · have hc : Continuous (fun a : ℝ => Complex.cos (a : ℂ)) :=
      Complex.continuous_cos.comp Complex.continuous_ofReal
    simpa using hc
  · have hs : Continuous (fun a : ℝ => Complex.sin (a : ℂ)) :=
      Complex.continuous_sin.comp Complex.continuous_ofReal
    simpa using hs

noncomputable def projection (t : ℝ) : H →L[ℂ] H :=
  rankOne ℂ (unitVector (angle t)) (unitVector (angle t))

theorem continuous_projection : Continuous projection := by
  unfold projection
  simp only [rankOne_def']
  have hu := continuous_unitVector.comp continuous_angle
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := H)).continuous.comp hu).clm_comp
    ((innerSL ℂ).continuous.comp hu)

theorem projection_orthogonal (t : ℝ) : IsStarProjection (projection t) :=
  isStarProjection_rankOne_self (norm_unitVector _)

theorem projection_norm (t : ℝ) : ‖projection t‖ = 1 := by
  simp [projection, norm_unitVector]

theorem projection_rank (t : ℝ) : LinearMap.rank (projection t).toLinearMap = 1 := by
  unfold projection
  exact rank_rankOne (norm_ne_zero_iff.mp (by rw [norm_unitVector]; norm_num))
    (norm_ne_zero_iff.mp (by rw [norm_unitVector]; norm_num))

theorem projection_passive (t : ℝ) :
    projection t ∘L (ContinuousLinearMap.id ℂ H) ∘L projection t = projection t := by
  have h := (projection_orthogonal t).isIdempotentElem.eq
  simpa [ContinuousLinearMap.mul_def] using h

theorem measurement_condition_fails :
    projection 1 ∘L projection 0 ≠ projection 0 := by
  intro h
  let x := unitVector (angle 0)
  have hx : projection 0 x = x := by
    simp [projection, x, norm_unitVector]
  have he := DFunLike.congr_fun h x
  rw [ContinuousLinearMap.comp_apply, hx, projection, rankOne_apply, inner_unitVector,
    angle_zero, angle_one, sub_zero, Real.cos_neg] at he
  have hn := congrArg norm he
  rw [norm_smul, norm_unitVector, mul_one, Complex.norm_real, Real.norm_eq_abs,
    show ‖x‖ = 1 from norm_unitVector _] at hn
  have hp : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo (by
    constructor <;> linarith [Real.pi_gt_three])
  have hc : Real.cos 1 < 1 := by
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1) le_rfl hπ zero_lt_one
  rw [abs_of_pos hp] at hn
  exact hc.ne hn

/-- The reverse product takes the right endpoint of each interval. -/
noncomputable def monitoring {a b : ℝ} (p : Partition a b) : H →L[ℂ] H :=
  Partition.rec (motive := fun _ _ _ => H →L[ℂ] H)
    (fun _ => ContinuousLinearMap.id ℂ H)
    (fun {_ y _} _ _ tail => tail.comp (projection y)) p

@[simp]
theorem monitoring_point (a : ℝ) :
    monitoring (.point a) = ContinuousLinearMap.id ℂ H := rfl

@[simp]
theorem monitoring_step {a b c : ℝ} (h : a < b) (p : Partition b c) :
    monitoring (.step h p) = (monitoring p).comp (projection b) := rfl

theorem monitoring_apply_unitVector {a b : ℝ} (p : Partition a b) :
    monitoring p (unitVector (angle a)) =
      (p.cosine angle : ℂ) • unitVector (angle b) := by
  induction p with
  | point => simp
  | @step x y z h tail ih =>
    rw [monitoring_step, ContinuousLinearMap.comp_apply, projection, rankOne_apply,
      inner_unitVector, ContinuousLinearMap.map_smul, ih, smul_smul, Partition.cosine_step]
    push_cast
    rw [mul_comm]

theorem monitoring_near_both (p : Partition 0 1) {ε : ℝ} (hε : 0 < ε) :
    (∃ q, p ≤ q ∧ ‖monitoring q (unitVector (angle 0))‖ < ε) ∧
    (∃ q, p ≤ q ∧
      ‖monitoring q (unitVector (angle 0)) - unitVector (angle 1)‖ < ε) := by
  obtain ⟨q, hq, hz⟩ := exists_cosine_near_zero zero_lt_one p hε
  obtain ⟨r, hr, ho⟩ := p.exists_cosine_near_one continuous_angle hε
  constructor
  · refine ⟨q, hq, ?_⟩
    simpa [monitoring_apply_unitVector, norm_smul, norm_unitVector, Complex.norm_real,
      Real.norm_eq_abs] using hz
  · refine ⟨r, hr, ?_⟩
    rw [monitoring_apply_unitVector]
    conv_lhs => arg 1; arg 2; rw [← one_smul ℂ (unitVector (angle 1))]
    rw [← sub_smul, norm_smul, norm_unitVector, mul_one]
    have he : (r.cosine angle : ℂ) - 1 = ((r.cosine angle - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact ho

theorem no_limit_on_initial_vector :
    ¬ ∃ z : H, Tendsto (fun p : Partition 0 1 => monitoring p (unitVector (angle 0)))
      atTop (𝓝 z) := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  rintro ⟨z, hz⟩
  let x := unitVector (angle 0)
  let y := unitVector (angle 1)
  have hy : ‖y‖ = 1 := norm_unitVector _
  have h := Metric.tendsto_nhds.mp hz (1 / 4) (by norm_num)
  obtain ⟨p, hp⟩ := eventually_atTop.mp h
  obtain ⟨⟨q, hq, hq₀⟩, ⟨r, hr, hr₁⟩⟩ := monitoring_near_both p (by norm_num : 0 < (1 : ℝ) / 4)
  have htq := hp q hq
  have htr := hp r hr
  rw [dist_eq_norm] at htq htr
  have hzero : ‖z‖ < 1 / 2 := calc
    ‖z‖ ≤ ‖z - monitoring q x‖ + ‖monitoring q x‖ := by
      simpa only [add_comm, norm_sub_rev] using norm_le_insert (monitoring q x) z
    _ < 1 / 2 := by rw [norm_sub_rev]; linarith
  have hone : ‖y - z‖ < 1 / 2 := calc
    ‖y - z‖ ≤ ‖y - monitoring r x‖ + ‖monitoring r x - z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 1 / 2 := by rw [norm_sub_rev y]; linarith
  have hbad : ‖y‖ < 1 := by
    refine (norm_le_insert z y).trans_lt ?_
    rw [norm_sub_rev z]
    linarith
  linarith

theorem no_strong_limit :
    ¬ ∃ T : H →L[ℂ] H, ∀ x : H,
      Tendsto (fun p : Partition 0 1 => monitoring p x) atTop (𝓝 (T x)) := by
  rintro ⟨T, hT⟩
  exact no_limit_on_initial_vector ⟨_, hT _⟩

end PassiveProjectionProducts
