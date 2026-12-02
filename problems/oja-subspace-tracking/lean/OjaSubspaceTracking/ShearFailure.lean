import OjaSubspaceTracking.OscillatoryShear
import OjaSubspaceTracking.ScalarAngle

namespace OjaSubspaceTracking

open WithLp Set Filter Real
open scoped Topology

noncomputable section

private theorem slope_sine_bounded (w a : ℝ) (ha : |a| ≤ 1) :
    slopeAngleSine w a ≤ |w| + 1 / Real.sqrt 2 := by
  have hden : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have haDen : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + a ^ 2 by nlinarith)
    simpa only [Real.sqrt_one] using h
  have hwDen : 1 ≤ Real.sqrt (1 + w ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + w ^ 2 by nlinarith)
    simpa only [Real.sqrt_one] using h
  have hd : Real.sqrt (1 + a ^ 2) ≤ Real.sqrt ((1 + w ^ 2) * (1 + a ^ 2)) := by
    rw [Real.sqrt_mul (by positivity)]
    exact le_mul_of_one_le_left hden.le hwDen
  have hSin : |a| / Real.sqrt (1 + a ^ 2) ≤ 1 / Real.sqrt 2 := by
    have := physicalSine_strictMono.monotoneOn (abs_nonneg a) (by simp) ha
    simpa [physicalSine, sq_abs, one_add_one_eq_two] using this
  calc
    _ ≤ |w - a| / Real.sqrt (1 + a ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hden hd
    _ ≤ (|w| + |a|) / Real.sqrt (1 + a ^ 2) :=
      div_le_div_of_nonneg_right (abs_sub _ _) hden.le
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (div_le_self (abs_nonneg _) haDen) hSin

private theorem continuous_slope_sine_one : Continuous (fun w : ℝ ↦ slopeAngleSine w 1) := by
  unfold slopeAngleSine
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro w
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

private theorem slope_sine_zero_one : slopeAngleSine 0 1 = 1 / Real.sqrt 2 := by
  norm_num [slopeAngleSine]

/-- The original oscillatory frame speed has no uniform upper bound. -/
theorem oscillatory_shear_has_unbounded_speed :
    ∀ B : ℝ, ∃ t ≥ 0, B < 2 * t * Real.cos (t ^ 2) := by
  intro B
  let q (n : ℕ) := Real.sqrt ((n : ℝ) * (2 * Real.pi))
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_mul_const_atTop_of_pos (by positivity : 0 < 2 * Real.pi)).mpr hn)
  obtain ⟨n, hn⟩ := (hq.eventually_gt_atTop (B / 2)).exists
  have hnq : q n ^ 2 = n * (2 * Real.pi) := Real.sq_sqrt (by positivity)
  refine ⟨q n, Real.sqrt_nonneg _, ?_⟩
  rw [hnq, Real.cos_nat_mul_two_pi, mul_one]
  linarith

/-- The normalized physical line distance has exact nonzero limit superior, including w₀ = 0. -/
theorem oscillatory_shear_physical_limsup {ε : ℝ} (hε : 0 < ε) (w₀ : ℝ) :
    limsup (fun t ↦ slopeAngleSine (shearSlope oscillatoryShear ε 0 w₀ t)
      (oscillatoryShear t)) atTop = 1 / Real.sqrt 2 := by
  let w := shearSlope oscillatoryShear ε 0 w₀
  let f (t : ℝ) := slopeAngleSine (w t) (oscillatoryShear t)
  let L : ℝ := 1 / Real.sqrt 2
  have hw := oscillatory_shearSlope_tends_to_zero hε w₀
  have hU (t : ℝ) : f t ≤ |w t| + L := slope_sine_bounded _ _ (Real.abs_sin_le_one (t ^ 2))
  have hwA : Tendsto (fun t ↦ |w t|) atTop (𝓝 0) := by simpa using hw.abs
  have hB : atTop.IsBoundedUnder (· ≤ ·) f := by
    refine ⟨1 + L, ?_⟩
    change ∀ᶠ t in atTop, f t ≤ 1 + L
    filter_upwards [hwA.eventually (Iio_mem_nhds zero_lt_one)] with t ht
    exact (hU t).trans (add_le_add_left (le_of_lt ht) L)
  have hC : atTop.IsCoboundedUnder (· ≤ ·) f :=
    IsCoboundedUnder.of_frequently_ge (.of_forall fun t ↦
      div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  change limsup f atTop = L
  apply le_antisymm
  · refine (limsup_le_iff hC hB).mpr fun b hb ↦ ?_
    have hM : Tendsto (fun t ↦ |w t| + L) atTop (𝓝 L) := by
      simpa only [zero_add] using hwA.add_const L
    filter_upwards [hM.eventually (Iio_mem_nhds hb)] with t ht
    exact (hU t).trans_lt ht
  · refine le_limsup_of_le hB fun b hb ↦ ?_
    let q (n : ℕ) := Real.sqrt (Real.pi / 2 + n * (2 * Real.pi))
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos (by positivity : 0 < 2 * Real.pi)).mpr hn
    have hp' : Tendsto (fun n : ℕ ↦ Real.pi / 2 + n * (2 * Real.pi)) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      filter_upwards [(tendsto_atTop.1 hp) (b - Real.pi / 2)] with n hn'
      linarith
    have hq : Tendsto q atTop atTop := Real.tendsto_sqrt_atTop.comp hp'
    have hqsin (n : ℕ) : oscillatoryShear (q n) = 1 := by
      change Real.sin ((q n) ^ 2) = 1
      rw [show (q n) ^ 2 = Real.pi / 2 + n * (2 * Real.pi) from Real.sq_sqrt (by positivity),
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hf : Tendsto (f ∘ q) atTop (𝓝 L) := by
      have h := continuous_slope_sine_one.continuousAt.tendsto.comp (hw.comp hq)
      rw [slope_sine_zero_one] at h
      refine h.congr fun n ↦ ?_
      change slopeAngleSine (w (q n)) 1 = slopeAngleSine (w (q n)) (oscillatoryShear (q n))
      rw [hqsin]
    exact le_of_tendsto hf (hq.eventually hb)

/-- The limiting physical angle uses the same distance as the general theorem. -/
theorem oscillatory_shear_line_limsup {ε : ℝ} (hε : 0 < ε) (w₀ : ℝ) :
    limsup (fun t ↦ directedPlaneSine
      (physicalLine (shearSlope oscillatoryShear ε 0 w₀ t))
      (physicalLine (oscillatoryShear t))) atTop = 1 / Real.sqrt 2 := by
  simpa only [physical_line_directed_sine] using oscillatory_shear_physical_limsup hε w₀

end

end OjaSubspaceTracking
