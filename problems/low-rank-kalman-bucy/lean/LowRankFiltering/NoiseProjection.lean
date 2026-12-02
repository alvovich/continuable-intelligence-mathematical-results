import LowRankFiltering.ProjectedDynamics
import LowRankFiltering.ObservationCrossCovariance

/-! # The adjoints of the actual Wiener integrals supply deterministic test inputs -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

theorem windowKernel_pairing {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (f : ℝ → ℝ) (hf : Continuous f) (g : Lp ℝ 2 (timeMeasure T)) :
    ⟪windowKernel hT f hf 0 t,g⟫_ℝ = ∫ r in 0..t, f r * g r := by
  rw [L2.inner_def,intervalIntegral.integral_of_le ht.1]
  have he : (fun r => ⟪windowKernel hT f hf 0 t r,g r⟫_ℝ) =ᵐ[timeMeasure T]
      (Ioc 0 t).indicator (fun r => f r * g r) := by
    filter_upwards [windowKernel_coeFn hT f hf 0 t] with r hr
    rw [Real.inner_apply, hr]
    by_cases h : r ∈ Ioc 0 t <;> simp [h]
  rw [integral_congr_ae he,MeasureTheory.integral_indicator measurableSet_Ioc]
  change (∫ r in Ioc 0 t, f r * g r ∂volume.restrict (Icc 0 T)) = _
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc 0 t ⊆ Icc 0 T from fun _ hr => ⟨hr.1.le,hr.2.trans ht.2⟩)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H D Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {J K : Type*} [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {F : ℝ → H →L[ℝ] H} {T : ℝ} (hT : 0 ≤ T)

noncomputable def projectedNoiseKernel {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (z : Lp ℝ 2 P) : Lp ℝ 2 (timeMeasure T) :=
  (wienerIntegral hB hT).toContinuousLinearMap.adjoint z

theorem intervalIntegrable_projectedNoiseKernel {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (z : Lp ℝ 2 P) :
    IntervalIntegrable (fun r => projectedNoiseKernel hT hB z r) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact (Lp.memLp (projectedNoiseKernel hT hB z)).integrable (by norm_num)

theorem brownian_projection {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (z : Lp ℝ 2 P) (s : Horizon T) :
    ⟪brownianLp hB (brownianTime s),z⟫_ℝ =
      ∫ r in 0..s.val, projectedNoiseKernel hT hB z r := by
  rw [← wienerIntegral_pulse hB hT s]
  change ⟪(wienerIntegral hB hT).toContinuousLinearMap (clockPulse s),z⟫_ℝ = _
  rw [← adjoint_inner_right,← windowKernel_const_clock hT s]
  change ⟪windowKernel hT (fun _ => 1) continuous_const 0 s.val,
    projectedNoiseKernel hT hB z⟫_ℝ = _
  rw [windowKernel_pairing hT s.property]
  simp only [one_mul]

noncomputable def projectedNoise (hW : ∀ j, IsPreBrownianReal (W j) P)
    (b : J → D) (z : Lp ℝ 2 P) (r : ℝ) : D :=
  ∑ j, projectedNoiseKernel hT (hW j) z r • b j

theorem intervalIntegrable_projectedNoise (hW : ∀ j, IsPreBrownianReal (W j) P)
    (b : J → D) (z : Lp ℝ 2 P) :
    IntervalIntegrable (projectedNoise hT hW b z) volume 0 T := by
  unfold projectedNoise
  let f (j : J) (r : ℝ) := projectedNoiseKernel hT (hW j) z r • b j
  have h : IntervalIntegrable (∑ j, f j) volume 0 T := by
    apply IntervalIntegrable.sum Finset.univ
    intro j _
    exact intervalIntegrable_continuous_operator hT
      (continuousOn_const (c := (ContinuousLinearMap.id ℝ ℝ).smulRight (b j)))
      (intervalIntegrable_projectedNoiseKernel hT (hW j) z)
  have he : (fun r => ∑ j, f j r) = ∑ j, f j := by
    funext r
    rw [Finset.sum_apply]
  change IntervalIntegrable (fun r => ∑ j, f j r) volume 0 T
  rwa [he]

set_option maxHeartbeats 1850000 in
-- Move the actual Wiener integrals onto deterministic kernels and reassemble the forcing.
theorem noiseIntegralSum_projection (E : ContinuousFrame F T)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (z : Lp ℝ 2 P)
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : H) :
    ⟪noiseIntegralSum hW hT (sourceKernel E hG b hT t t u),z⟫_ℝ =
      ⟪u,E.forward t (∫ r in 0..t, E.backward r (G r (projectedNoise hT hW b z r)))⟫_ℝ := by
  let L := (innerSL ℝ u).comp (E.forward t)
  let x (r : ℝ) := E.backward r (G r (projectedNoise hT hW b z r))
  have hX : IntervalIntegrable x volume 0 T :=
    intervalIntegrable_continuous_operator hT E.backwardContinuous.continuousOn
      (intervalIntegrable_continuous_operator hT hG.continuousOn
        (intervalIntegrable_projectedNoise hT hW b z))
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  change _ = L (∫ r in 0..t, x r)
  rw [← L.intervalIntegral_comp_comm (hX.mono_set hsub)]
  unfold noiseIntegralSum
  simp only [sum_inner]
  let f (j : J) (r : ℝ) := sourceWaveform E G b t u j r * projectedNoiseKernel hT (hW j) z r
  have he (j : J) : ⟪wienerIntegral (hW j) hT (sourceKernel E hG b hT t t u j),z⟫_ℝ =
      ∫ r in 0..t, f j r := by
    change ⟪(wienerIntegral (hW j) hT).toContinuousLinearMap
      (sourceKernel E hG b hT t t u j),z⟫_ℝ = _
    rw [← adjoint_inner_right]
    exact windowKernel_pairing hT ht _ _ _
  simp_rw [he]
  have hInt (j : J) : IntervalIntegrable (f j) volume 0 T := by
    let C (r : ℝ) := (sourceWaveform E G b t u j r) • ContinuousLinearMap.id ℝ ℝ
    have hC : Continuous C := (continuous_sourceWaveform E hG b t u j).smul continuous_const
    exact intervalIntegrable_continuous_operator hT hC.continuousOn
      (intervalIntegrable_projectedNoiseKernel hT (hW j) z)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hInt j).mono_set hsub)]
  apply intervalIntegral.integral_congr
  intro r _
  change (∑ j, sourceWaveform E G b t u j r * projectedNoiseKernel hT (hW j) z r) = L (x r)
  unfold x projectedNoise
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  change sourceWaveform E G b t u j r * projectedNoiseKernel hT (hW j) z r =
    projectedNoiseKernel hT (hW j) z r * sourceWaveform E G b t u j r
  exact mul_comm _ _

theorem linearGaussianState_projection (E : ContinuousFrame F T) (X0 : H →L[ℝ] Lp ℝ 2 P)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) (b : J → D)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (z : Lp ℝ 2 P)
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : H) :
    ⟪linearGaussianState E X0 hG b hW hT t u,z⟫_ℝ =
      ⟪u,forcedFrame F E (X0.adjoint z) (fun r => G r (projectedNoise hT hW b z r)) t⟫_ℝ := by
  unfold linearGaussianState forcedFrame
  rw [inner_add_left,noiseIntegralSum_projection hT E hG b hW z ht,
    ← adjoint_inner_right,adjoint_inner_left,map_add,inner_add_right]

theorem linearGaussianError_projection (E : ContinuousFrame F T) (X0 : H →L[ℝ] Lp ℝ 2 P)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (z : Lp ℝ 2 P) {t : ℝ} (ht : t ∈ Icc 0 T) (u : H) :
    ⟪linearGaussianError E X0 hG hL b c hW hN hT t u,z⟫_ℝ =
      ⟪u,forcedFrame F E (X0.adjoint z)
        (fun r => G r (projectedNoise hT hW b z r) - L r (projectedNoise hT hN c z r)) t⟫_ℝ := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have hGInt := intervalIntegrable_continuous_operator hT E.backwardContinuous.continuousOn
    (intervalIntegrable_continuous_operator hT hG.continuousOn
      (intervalIntegrable_projectedNoise hT hW b z))
  have hLInt := intervalIntegrable_continuous_operator hT E.backwardContinuous.continuousOn
    (intervalIntegrable_continuous_operator hT hL.continuousOn
      (intervalIntegrable_projectedNoise hT hN c z))
  unfold linearGaussianError
  rw [inner_sub_left,linearGaussianState_projection hT E X0 hG b hW z ht,
    noiseIntegralSum_projection hT E hL c hN z ht]
  simp only [forcedFrame,map_sub]
  rw [intervalIntegral.integral_sub (hGInt.mono_set hsub) (hLInt.mono_set hsub)]
  simp only [map_add,map_sub,inner_add_right,inner_sub_right]
  abel

end LowRankFiltering
