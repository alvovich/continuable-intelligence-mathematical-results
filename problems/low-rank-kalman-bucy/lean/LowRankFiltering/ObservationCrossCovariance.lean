import LowRankFiltering.GeneralGaussianState
import LowRankFiltering.ParametricKernels

/-! # The actual gain from the Riccati solution cancels all past observation covariances -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H D Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {J K : Type*} [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

set_option maxHeartbeats 1300000 in
-- The identities for moving vector tests use the exact deterministic Wiener windows.
theorem continuousOn_linearGaussianState (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    (u : ℝ → H) (hu : Continuous u) :
    ContinuousOn (fun t => linearGaussianState B X0 hG b hW hT t (u t)) (Icc 0 T) := by
  unfold linearGaussianState noiseIntegralSum
  have hB : Continuous (fun s => (B.forward s).adjoint) :=
    adjoint.continuous.comp B.forwardContinuous
  apply (X0.continuous.comp (hB.clm_apply hu)).continuousOn.add
  apply continuousOn_finsetSum
  intro j _
  let g (p : ℝ × ℝ) := sourceWaveform B G b p.1 (u p.1) j p.2
  have hg : Continuous g := by
    unfold g sourceWaveform frameTransition
    exact (hu.comp continuous_fst).inner
      (((B.forwardContinuous.comp continuous_fst).mul
        (B.backwardContinuous.comp continuous_snd)).clm_apply
        ((hG.comp continuous_snd).clm_apply continuous_const))
  exact (wienerIntegral (hW j) hT).continuous.comp_continuousOn
    (continuousOn_parametricWindow hT g hg)

section Observation
variable [CompleteSpace Y]

noncomputable def linearObservationDrift (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    (C : ℝ → H →L[ℝ] Y) (c : K → Y) (k : K) (s : ℝ) : Lp ℝ 2 P :=
  linearGaussianState B X0 hG b hW hT s ((C s).adjoint (c k))

omit [Fintype K] in
theorem continuousOn_linearObservationDrift (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    {C : ℝ → H →L[ℝ] Y} (hC : Continuous C) (c : K → Y) (k : K) :
    ContinuousOn (linearObservationDrift B X0 hG b hW hT C c k) (Icc 0 T) :=
  continuousOn_linearGaussianState B X0 hG b hW hT _
    ((adjoint.continuous.comp hC).clm_apply continuous_const)

noncomputable def linearObservation (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    (C : ℝ → H →L[ℝ] Y) (c : K → Y) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (p : K × Horizon T) : Lp ℝ 2 P :=
  (∫ r in 0..p.2.val, linearObservationDrift B X0 hG b hW hT C c p.1 r) +
    brownianLp (hN p.1) (brownianTime p.2)

end Observation

variable [IsProbabilityMeasure P]

private theorem noiseIntegralSum_inner_brownian
    (hN : ∀ k, IsPreBrownianReal (N k) P) (hT : 0 ≤ T)
    (hNN : ∀ k l, k ≠ l → ∀ s r : Horizon T, N k (brownianTime s) ⟂ᵢ[P] N l (brownianTime r))
    (f : K → Lp ℝ 2 (timeMeasure T)) (k : K) (s : Horizon T) :
    ⟪noiseIntegralSum hN hT f,brownianLp (hN k) (brownianTime s)⟫_ℝ =
      ⟪f k,clockPulse s⟫_ℝ := by
  classical
  rw [← wienerIntegral_pulse (hN k) hT s]
  simp only [noiseIntegralSum,sum_inner]
  have h (l : K) : ⟪wienerIntegral (hN l) hT (f l),
      wienerIntegral (hN k) hT (clockPulse s)⟫_ℝ = if l = k then ⟪f k,clockPulse s⟫_ℝ else 0 := by
    split_ifs with he
    · subst l
      exact (wienerIntegral (hN k) hT).inner_map_map _ _
    · exact wienerIntegral_independent_noises (hN l) hT (hN k) (hNN l k he) _ _
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

set_option maxHeartbeats 1400000 in
-- Compute the exact sign and truncation of the observation noise covariance.
theorem linearGaussianError_brownian_inner (E : ContinuousFrame F T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hNN : ∀ k l, k ≠ l → ∀ s r : Horizon T, N k (brownianTime s) ⟂ᵢ[P] N l (brownianTime r))
    (hWN : ∀ j k (s r : Horizon T), W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r))
    (hXN : ∀ v k (s : Horizon T), ⟪X0 v,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0)
    (hT : 0 ≤ T) (k : K) (s : Horizon T) {t : ℝ} (hst : s.val ≤ t) (ht : t ≤ T) (u : H) :
    ⟪linearGaussianError E X0 hG hL b c hW hN hT t u,
      brownianLp (hN k) (brownianTime s)⟫_ℝ =
        -(∫ r in 0..s.val, sourceWaveform E L c t u k r) := by
  let f := sourceKernel E hG b hT t t u
  let g := sourceKernel E hL c hT t t u
  have he : ⟪noiseIntegralSum hW hT f,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0 := by
    rw [← wienerIntegral_pulse (hN k) hT s]
    simp only [noiseIntegralSum,sum_inner]
    exact Finset.sum_eq_zero (fun j _ =>
      wienerIntegral_independent_noises (hW j) hT (hN k) (hWN j k) _ _)
  change ⟪X0 ((E.forward t).adjoint u) + noiseIntegralSum hW hT f -
    noiseIntegralSum hN hT g,brownianLp (hN k) (brownianTime s)⟫_ℝ = _
  rw [inner_sub_left,inner_add_left,hXN,he,add_zero,zero_sub,
    noiseIntegralSum_inner_brownian hN hT hNN,← windowKernel_const_clock hT s]
  unfold g sourceKernel
  rw [windowKernel_nested_pairing hT s.property.1 hst ht]
  simp only [mul_one]

variable [CompleteSpace D] [CompleteSpace Y]

set_option maxHeartbeats 1950000 in
-- Actual mixed plant covariance against the complete past path cancels the measurement noise.
theorem linearGaussianError_observation_uncorrelated
    (E : ContinuousFrame F T) (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : OrthonormalBasis J ℝ D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hWW : ∀ j k, j ≠ k → ∀ s r : Horizon T, W j (brownianTime s) ⟂ᵢ[P] W k (brownianTime r))
    (hNN : ∀ k l, k ≠ l → ∀ s r : Horizon T, N k (brownianTime s) ⟂ᵢ[P] N l (brownianTime r))
    (hWN : ∀ j k (s r : Horizon T), W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r))
    (hXW : ∀ v j (s : Horizon T), ⟪X0 v,brownianLp (hW j) (brownianTime s)⟫_ℝ = 0)
    (hXN : ∀ v k (s : Horizon T), ⟪X0 v,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0)
    (hT : 0 ≤ T) {C : ℝ → H →L[ℝ] Y} (hC : Continuous C)
    (R : ℝ → H →L[ℝ] H)
    (h₀ : R 0 = initialCovariance X0)
    (hF : ∀ r ∈ Icc 0 T, F r = A r - R r * measurementGram (C r))
    (hGain : ∀ r ∈ Icc 0 T, L r = (R r).comp (C r).adjoint)
    (hR : ∀ r ∈ Icc 0 T, HasDerivAt R (A r * R r + R r * (A r).adjoint +
      processGram (G r) - R r * measurementGram (C r) * R r) r)
    (k : K) (s : Horizon T) {t : ℝ} (hst : s.val ≤ t) (ht : t ≤ T) (u : H) :
    ⟪linearGaussianError E X0 hG hL b c hW hN hT t u,
      linearObservation B X0 hG b hW hT C c hN (k,s)⟫_ℝ = 0 := by
  let e := linearGaussianError E X0 hG hL b c hW hN hT t u
  let d := linearObservationDrift B X0 hG b hW hT C c k
  have hd : IntervalIntegrable d volume 0 s.val := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_linearObservationDrift B X0 hG b hW hT hC c k).mono
    rw [uIcc_of_le s.property.1]
    exact Icc_subset_Icc le_rfl s.property.2
  change ⟪e,(∫ r in 0..s.val, d r) + brownianLp (hN k) (brownianTime s)⟫_ℝ = 0
  rw [inner_add_right]
  have hInt : ⟪e,∫ r in 0..s.val, d r⟫_ℝ =
      ∫ r in 0..s.val, ⟪e,d r⟫_ℝ :=
    ((innerSL ℝ e).intervalIntegral_comp_comm hd).symm
  rw [hInt,show ⟪e,brownianLp (hN k) (brownianTime s)⟫_ℝ = _ from
    linearGaussianError_brownian_inner E X0 hG hL b c hW hN hNN hWN hXN hT k s hst ht u]
  have hcross : (∫ r in 0..s.val, ⟪e,d r⟫_ℝ) =
      ∫ r in 0..s.val, sourceWaveform E L c t u k r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le s.property.1] at hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans s.property.2⟩
    let v := (C r).adjoint (c k)
    change ⟪linearGaussianError E X0 hG hL b c hW hN hT t u,
      linearGaussianState B X0 hG b hW hT r v⟫_ℝ = sourceWaveform E L c t u k r
    rw [linearGaussianError_state_inner E B X0 hG hL b c hW hN hWW hWN hXW hXN hT
      hr.1 (hr.2.trans hst) ht]
    have hQ : Continuous (fun a => processGram (G a)) :=
      hG.clm_comp (adjoint.continuous.comp hG)
    rw [mixedCovariance_is_Riccati E B C R (initialCovariance X0) hQ h₀ hF hR hrT]
    rw [sourceWaveform,hGain r hrT]
    rfl
  rw [hcross,add_neg_cancel]

end LowRankFiltering
