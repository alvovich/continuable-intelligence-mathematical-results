import OjaSubspaceTracking.ShearFlow

namespace OjaSubspaceTracking

open Real Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

def oscillatoryShear (t : ℝ) : ℝ := Real.sin (t ^ 2)

theorem continuous_oscillatoryShear : Continuous oscillatoryShear := by
  unfold oscillatoryShear
  fun_prop

/-- The derivative of the oscillatory shear in the original time coordinate. -/
theorem oscillatoryShear_derivative (t : ℝ) :
    HasDerivAt oscillatoryShear (2 * t * Real.cos (t ^ 2)) t := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h := (Real.hasDerivAt_sin (t ^ 2)).comp t h₁
  rw [mul_comm (Real.cos (t ^ 2)) (2 * t)] at h
  exact h

set_option maxHeartbeats 600000 in
-- The interval-integral comparisons and rational estimates compose several elaboration steps.
private theorem kernel_tail_ibp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    |∫ s in (t / 2)..t, Real.exp ((s - t) / ε) * oscillatoryShear s| ≤
      3 / t + 2 * ε / t ^ 2 := by
  let K (s : ℝ) := Real.exp ((s - t) / ε)
  let v (s : ℝ) := K s / (2 * s)
  let v' (s : ℝ) := K s / ε / (2 * s) - K s / (2 * s ^ 2)
  let c (s : ℝ) := -Real.cos (s ^ 2)
  let c' (s : ℝ) := 2 * s * oscillatoryShear s
  have hle : t / 2 ≤ t := by linarith
  have hu (s : ℝ) (hs : s ∈ uIcc (t / 2) t) : t / 2 ≤ s ∧ 0 < s := by
    rw [uIcc_of_le hle] at hs
    exact ⟨hs.1, (by positivity : 0 < t / 2).trans_le hs.1⟩
  have hK : Continuous K := by
    dsimp [K]
    fun_prop
  have hv (s : ℝ) (hs : s ∈ uIcc (t / 2) t) : HasDerivAt v (v' s) s := by
    have h₁ := (((hasDerivAt_id s).sub_const t).div_const ε).exp
    have h₂ := ((hasDerivAt_id s).const_mul 2)
    have h := h₁.div h₂ (show 2 * s ≠ 0 from mul_ne_zero (by norm_num) (hu s hs).2.ne')
    change HasDerivAt v ((K s * (1 / ε) * (2 * s) - K s * (2 * 1)) / (2 * s) ^ 2) s at h
    have hs₀ := (hu s hs).2.ne'
    rw [show (K s * (1 / ε) * (2 * s) - K s * (2 * 1)) / (2 * s) ^ 2 = v' s by
      dsimp [v']
      field_simp] at h
    exact h
  have hc (s : ℝ) : HasDerivAt c (c' s) s := by
    have h₁ : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h := ((Real.hasDerivAt_cos (s ^ 2)).comp s h₁).neg
    change HasDerivAt c (-(-Real.sin (s ^ 2) * (2 * s))) s at h
    convert h using 1
    dsimp [c', oscillatoryShear]
    ring
  have hcv' : ContinuousOn v' (uIcc (t / 2) t) := by
    refine ((hK.div_const ε).continuousOn.div (continuous_const.mul continuous_id).continuousOn
      (fun s hs ↦ mul_ne_zero (by norm_num) (hu s hs).2.ne')).sub ?_
    exact hK.continuousOn.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
      (fun s hs ↦ mul_ne_zero (by norm_num) (pow_ne_zero _ (hu s hs).2.ne'))
  have hcc : Continuous c := by dsimp [c]; fun_prop
  have hcc' : Continuous c' := by dsimp [c', oscillatoryShear]; fun_prop
  have hByParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun s hs ↦ (hv s hs).hasDerivWithinAt) (fun s _ ↦ (hc s).hasDerivWithinAt)
    hcv'.intervalIntegrable (hcc'.intervalIntegrable (t / 2) t)
  have hI : (∫ s in (t / 2)..t, K s * oscillatoryShear s) =
      v t * c t - v (t / 2) * c (t / 2) - ∫ s in (t / 2)..t, v' s * c s := by
    rw [← hByParts]
    apply intervalIntegral.integral_congr
    intro s hs
    change K s * oscillatoryShear s = (K s / (2 * s)) * (2 * s * oscillatoryShear s)
    have hs₀ : s ≠ 0 := (hu s hs).2.ne'
    field_simp
  have hc₁ (s : ℝ) : |c s| ≤ 1 := by
    simpa [c] using Real.abs_cos_le_one (s ^ 2)
  have hAB (s : ℝ) (hs : s ∈ uIcc (t / 2) t) : 0 ≤ K s / (2 * s) :=
    div_nonneg (Real.exp_nonneg _) (by have := (hu s hs).2; positivity)
  have huv₁ (s : ℝ) (hs : s ∈ uIcc (t / 2) t) :
      |v' s * c s| ≤ K s * (1 / (ε * t) + 2 / t ^ 2) := by
    have hs₀ := (hu s hs).2
    have hst := (hu s hs).1
    have hK₀ : 0 ≤ K s := Real.exp_nonneg _
    have h₁ : 1 / (2 * s) ≤ 1 / t :=
      one_div_le_one_div_of_le ht (by linarith)
    have h₂ : 1 / (2 * s ^ 2) ≤ 2 / t ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul hst hst (by positivity : 0 ≤ t / 2) hs₀.le]
    calc
      |v' s * c s| ≤ |v' s| * 1 := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hc₁ s) (abs_nonneg _)
      _ = |K s / ε / (2 * s) - K s / (2 * s ^ 2)| := by rw [mul_one]
      _ ≤ |K s / ε / (2 * s)| + |K s / (2 * s ^ 2)| := abs_sub _ _
      _ = K s / ε * (1 / (2 * s)) + K s * (1 / (2 * s ^ 2)) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ K s / ε * (1 / t) + K s * (2 / t ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left h₂ hK₀)
      _ = _ := by ring
  let d : ℝ := 1 / (ε * t) + 2 / t ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hRI : |∫ s in (t / 2)..t, v' s * c s| ≤ 1 / t + 2 * ε / t ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have hz := intervalIntegral.integral_mono_on hle
      ((hcv'.mul hcc.continuousOn).abs.intervalIntegrable)
      ((hK.mul continuous_const).intervalIntegrable (t / 2) t :
        IntervalIntegrable (fun s ↦ K s * d) volume (t / 2) t)
      (fun s hs ↦ huv₁ s (by rwa [uIcc_of_le hle]))
    refine hz.trans ?_
    change (∫ s in (t / 2)..t, K s * d) ≤ _
    rw [intervalIntegral.integral_mul_const, show (∫ s in (t / 2)..t, K s) =
      ε * (1 - Real.exp ((t / 2 - t) / ε)) by
        simpa [K] using kernel_integral hε.ne' t (t / 2) t]
    calc
      _ ≤ ε * d := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hε.le (sub_le_self _ (Real.exp_nonneg _))) hd
      _ = _ := by dsimp [d]; field_simp
  have hb (s : ℝ) (hs : s ∈ Icc (t / 2) t) : |v s * c s| ≤ 1 / t := by
    have hsv : s ∈ uIcc (t / 2) t := by rwa [uIcc_of_le hle]
    have hks : K s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs.2) hε.le)
    rw [abs_mul, abs_of_nonneg (hAB s hsv)]
    refine (mul_le_of_le_one_right (hAB s hsv) (hc₁ s)).trans ?_
    change K s / (2 * s) ≤ 1 / t
    exact (div_le_div_of_nonneg_right hks (by have := (hu s hsv).2; positivity)).trans
      (one_div_le_one_div_of_le ht (by linarith [hs.1]))
  change |∫ s in (t / 2)..t, K s * oscillatoryShear s| ≤ _
  rw [hI]
  calc
    _ ≤ |v t * c t - v (t / 2) * c (t / 2)| + |∫ s in (t / 2)..t, v' s * c s| := abs_sub _ _
    _ ≤ (1 / t + 1 / t) + (1 / t + 2 * ε / t ^ 2) :=
      add_le_add ((abs_sub _ _).trans
        (add_le_add (hb t ⟨hle, le_rfl⟩) (hb (t / 2) ⟨le_rfl, hle⟩))) hRI
    _ = _ := by ring

private theorem oscillatoryKernel_bound {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    |ε⁻¹ * ∫ s in 0..t, Real.exp ((s - t) / ε) * oscillatoryShear s| ≤
      Real.exp (-(t / (2 * ε))) + 3 / (ε * t) + 2 / t ^ 2 := by
  let f (s : ℝ) := Real.exp ((s - t) / ε) * oscillatoryShear s
  have hf : Continuous f := by
    dsimp [f, oscillatoryShear]
    fun_prop
  have h₁ :
      |∫ s in 0..(t / 2), f s| ≤ ε * Real.exp (-(t / (2 * ε))) := by
    have hd (s : ℝ) : |oscillatoryShear s| ≤ 1 := Real.abs_sin_le_one (s ^ 2)
    refine (abs_kernel_tail_le oscillatoryShear continuous_oscillatoryShear 1 hd hε
      t (show 0 ≤ t / 2 by positivity)).trans ?_
    simp only [one_mul]
    rw [show (t / 2 - t) / ε = -(t / (2 * ε)) by ring]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) hε.le
  have h₂ : |∫ s in (t / 2)..t, f s| ≤ 3 / t + 2 * ε / t ^ 2 := kernel_tail_ibp hε ht
  change |ε⁻¹ * ∫ s in 0..t, f s| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (t / 2))
    (hf.intervalIntegrable (t / 2) t), abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    _ ≤ ε⁻¹ * (|∫ s in 0..(t / 2), f s| + |∫ s in (t / 2)..t, f s|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * (ε * Real.exp (-(t / (2 * ε))) + (3 / t + 2 * ε / t ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (inv_nonneg.mpr hε.le)
    _ = _ := by field_simp; ring

/-- The actual physical slope in the unbounded-velocity example tends to zero. -/
theorem oscillatory_shearSlope_tends_to_zero {ε : ℝ} (hε : 0 < ε) (w₀ : ℝ) :
    Tendsto (shearSlope oscillatoryShear ε 0 w₀) atTop (𝓝 0) := by
  have hD (x : ℝ) (hx : 0 < x) :
      Tendsto (fun t : ℝ ↦ Real.exp (-(t / x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_div_const_atTop_of_pos hx |>.mpr tendsto_id)
  have h₁ := (hD ε hε).mul_const |w₀|
  have h₂ := hD (2 * ε) (by positivity)
  have hInverse : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₃ : Tendsto (fun t : ℝ ↦ 3 / (ε * t)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_zero] using
      hInverse.const_mul (3 * ε⁻¹)
  have h₄ : Tendsto (fun t : ℝ ↦ 2 / t ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hInverse.pow 2).const_mul 2
  have hU := h₁.add ((h₂.add h₃).add h₄)
  simp only [zero_mul, add_zero] at hU
  apply squeeze_zero_norm' ?_ hU
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, shearSlope_kernel, zero_sub, neg_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := add_le_add_right (oscillatoryKernel_bound hε ht)
    (Real.exp (-(t / ε)) * |w₀|)
  linarith

end

end OjaSubspaceTracking
