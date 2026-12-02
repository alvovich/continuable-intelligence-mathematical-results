import LowRankFiltering.GaussianProjection
import LowRankFiltering.NoiseProjection

/-! # The actual state minus its linear error is measurable from the observed past -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H D Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {J K : Type*} [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

private theorem ae_zero_of_zero_primitive {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hInt : IntervalIntegrable f volume 0 T)
    (h : ∀ t ∈ Icc 0 T, (∫ r in 0..t, f r) = 0) :
    ∀ᵐ s, s ∈ Icc 0 T → f s = 0 := by
  filter_upwards [hInt.ae_hasDerivAt_integral,
    Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := T)] with s hs hs' ht
  have hso := hs'.mpr ht
  have his : s ∈ uIcc 0 T := by simpa only [uIcc_of_le hT] using ht
  have he : (0 : ℝ → ℝ) =ᶠ[𝓝 s] (fun t => ∫ r in 0..t, f r) := by
    filter_upwards [Ioo_mem_nhds hso.1 hso.2] with t ht'
    exact (h t ⟨ht'.1.le,ht'.2.le⟩).symm
  exact (hs his 0 left_mem_uIcc).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he.symm)

set_option maxHeartbeats 2200000 in
-- An L² test orthogonal to observations annihilates the observer through its projected ODE.
theorem linearGaussianEstimate_past_measurable
    (E : ContinuousFrame F T) (B : ContinuousFrame A T)
    (hA : Continuous A) (hF' : Continuous F)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : OrthonormalBasis K ℝ Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hT : 0 ≤ T) {C : ℝ → H →L[ℝ] Y} (hC : Continuous C)
    (hF : ∀ s ∈ Icc 0 T, F s = A s - (L s).comp (C s)) (u : H) :
    linearGaussianState B X0 hG b hW hT T u -
      linearGaussianError E X0 hG hL b c hW hN hT T u ∈
        lpMeas ℝ ℝ (gaussianObservationHistory (linearObservation B X0 hG b hW hT C c hN)) 2 P := by
  let y := linearObservation B X0 hG b hW hT C c hN
  let U := Submodule.span ℝ (range y)
  let M := lpMeas ℝ ℝ (gaussianObservationHistory y) 2 P
  let estimate := linearGaussianState B X0 hG b hW hT T u -
    linearGaussianError E X0 hG hL b c hW hN hT T u
  have hUM₀ : U ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    refine StronglyMeasurable.aestronglyMeasurable (Measurable.stronglyMeasurable ?_)
    apply Measurable.of_comap_le
    exact le_iSup (fun p : K × Horizon T =>
      MeasurableSpace.comap (y p : Ω → ℝ) (inferInstance : MeasurableSpace ℝ)) p
  have hClosed : IsClosed (M : Set (Lp ℝ 2 P)) :=
    isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (gaussianObservationHistory_le y)
  have hUM : U.topologicalClosure ≤ M := closure_minimal hUM₀ hClosed
  suffices h : estimate ∈ Uᗮᗮ by
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h
    exact hUM h
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  have hy (p : K × Horizon T) : ⟪y p,z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span (mem_range_self p))
  let w (s : ℝ) := G s (projectedNoise hT hW b z s)
  let v (s : ℝ) := projectedNoise hT hN (⇑c) z s
  let ℓ (s : ℝ) := L s (v s)
  let x := forcedFrame A B (X0.adjoint z) w
  let e := forcedFrame F E (X0.adjoint z) (fun s => w s - ℓ s)
  have hw : IntervalIntegrable w volume 0 T :=
    intervalIntegrable_continuous_operator hT hG.continuousOn
      (intervalIntegrable_projectedNoise hT hW b z)
  have hℓ : IntervalIntegrable ℓ volume 0 T :=
    intervalIntegrable_continuous_operator hT hL.continuousOn
      (intervalIntegrable_projectedNoise hT hN (⇑c) z)
  have hx := forcedFrame_absCont hA hT B (X0.adjoint z) hw
  have he := forcedFrame_absCont hF' hT E (X0.adjoint z) (hw.sub hℓ)
  have hProj (k : K) :
      ∀ᵐ r, r ∈ Icc 0 T → projectedNoiseKernel hT (hN k) z r =
        -⟪c k,C r (x r)⟫_ℝ := by
    let g (r : ℝ) := ⟪c k,C r (x r)⟫_ℝ + projectedNoiseKernel hT (hN k) z r
    have hC' : ContinuousOn (fun r => ⟪c k,C r (x r)⟫_ℝ) (Icc 0 T) := by
      apply continuousOn_const.inner
      apply hC.continuousOn.clm_apply
      simpa only [uIcc_of_le hT] using hx.continuousOn
    have hCInt : IntervalIntegrable (fun r => ⟪c k,C r (x r)⟫_ℝ) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hT]
    have hInt := intervalIntegrable_projectedNoiseKernel hT (hN k) z
    have hzero (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ r in 0..t, g r) = 0 := by
      have hp := hy (k,⟨t,ht⟩)
      let d := linearObservationDrift B X0 hG b hW hT C c k
      have hs : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1,uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl ht.2
      have hD : IntervalIntegrable d volume 0 t := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        exact (continuousOn_linearObservationDrift B X0 hG b hW hT hC c k).mono
          (Icc_subset_Icc le_rfl ht.2)
      change ⟪(∫ r in 0..t, d r) + brownianLp (hN k) (brownianTime (⟨t,ht⟩ : Horizon T)),z⟫_ℝ =
        0 at hp
      rw [inner_add_left,brownian_projection hT (hN k) z] at hp
      have hIp : ⟪(∫ r in 0..t, d r),z⟫_ℝ = ∫ r in 0..t, ⟪c k,C r (x r)⟫_ℝ := by
        rw [real_inner_comm]
        have hMv := ((innerSL ℝ z).intervalIntegral_comp_comm hD).symm
        change ⟪z,∫ r in 0..t, d r⟫_ℝ = ∫ r in 0..t, ⟪z,d r⟫_ℝ at hMv
        rw [hMv]
        apply intervalIntegral.integral_congr
        intro r hr
        have hr' : r ∈ Icc 0 T := by simpa only [uIcc_of_le hT] using hs hr
        dsimp only [d,linearObservationDrift]
        rw [real_inner_comm _ z,linearGaussianState_projection hT B X0 hG b hW z hr',
          adjoint_inner_left]
      unfold g
      rw [intervalIntegral.integral_add (hCInt.mono_set hs) (hInt.mono_set hs)]
      exact hIp ▸ hp
    filter_upwards [ae_zero_of_zero_primitive hT (hCInt.add hInt) hzero] with r hr hs
    have he' := hr hs
    change ⟪c k,C r (x r)⟫_ℝ + projectedNoiseKernel hT (hN k) z r = 0 at he'
    linarith
  have hVe : ∀ᵐ r, r ∈ Icc 0 T → v r = -(C r (x r)) := by
    filter_upwards [ae_all_iff.mpr hProj] with r hr hs
    have he' (k : K) := hr k hs
    change (∑ k, projectedNoiseKernel hT (hN k) z r • c k) = _
    simp_rw [he',neg_smul,Finset.sum_neg_distrib,c.sum_repr']
  have hDiff0 : (fun r => x r-e r) 0 = 0 := by
    simp [x,e,forcedFrame_zero]
  have hDeriv : ∀ᵐ r, r ∈ Icc 0 T →
      HasDerivAt (fun s => x s-e s) (F r (x r-e r)) r := by
    filter_upwards [forcedFrame_derivative_ae hT B (X0.adjoint z) hw,
      forcedFrame_derivative_ae hT E (X0.adjoint z) (hw.sub hℓ),hVe] with r hx' he' hv hr
    have h := (hx' hr).sub (he' hr)
    apply h.congr_deriv
    change (A r (x r) + w r) - (F r (e r) + (w r - ℓ r)) = _
    unfold ℓ
    rw [hv hr]
    have hcross : F r (x r) = A r (x r) - L r (C r (x r)) := by rw [hF r hr]; rfl
    rw [map_sub,hcross,map_neg]
    abel
  have hEq := homogeneousFrame_unique_zero hF' hT E (hx.sub he) hDiff0 hDeriv
    T ⟨hT,le_rfl⟩
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  rw [real_inner_comm estimate z]
  change ⟪linearGaussianState B X0 hG b hW hT T u -
    linearGaussianError E X0 hG hL b c hW hN hT T u,z⟫_ℝ = 0
  rw [inner_sub_left,linearGaussianState_projection hT B X0 hG b hW z ht,
    linearGaussianError_projection hT E X0 hG hL b c hW hN z ht]
  change ⟪u,x T⟫_ℝ - ⟪u,e T⟫_ℝ = 0
  have hSame : x T = e T := sub_eq_zero.mp (show x T - e T = 0 from hEq)
  rw [hSame,sub_self]

end LowRankFiltering
