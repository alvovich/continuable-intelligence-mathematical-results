import LowRankFiltering.CommonNoise
import LowRankFiltering.MixedCovariance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exact common-source stochastic convolution in finite dimensions -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H D Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {J K : Type*} [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

noncomputable def frameTransition (E : ContinuousFrame F T) (t s : ℝ) : H →L[ℝ] H :=
  E.forward t * E.backward s

omit [CompleteSpace H] in
theorem frameTransition_comp (E : ContinuousFrame F T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (t r : ℝ) : frameTransition E t s * frameTransition E s r = frameTransition E t r := by
  unfold frameTransition
  calc
    _ = E.forward t * (E.backward s * E.forward s) * E.backward r := by noncomm_ring
    _ = _ := by rw [E.inverse' s hs,mul_one]

omit [CompleteSpace H] in
theorem frameTransition_forward (E : ContinuousFrame F T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (t : ℝ) : frameTransition E t s * E.forward s = E.forward t := by
  unfold frameTransition
  rw [mul_assoc,E.inverse' s hs,mul_one]

noncomputable def processGram (G : D →L[ℝ] H) : H →L[ℝ] H := G.comp G.adjoint

noncomputable def initialCovariance (X0 : H →L[ℝ] Lp ℝ 2 P) : H →L[ℝ] H :=
  X0.adjoint.comp X0

noncomputable def sourceWaveform (E : ContinuousFrame F T) (G : ℝ → D →L[ℝ] H)
    (b : J → D) (t : ℝ) (u : H) (j : J) (r : ℝ) : ℝ :=
  ⟪u,frameTransition E t r (G r (b j))⟫_ℝ

omit [CompleteSpace H] [CompleteSpace D] [Fintype J] in
theorem continuous_sourceWaveform (E : ContinuousFrame F T) {G : ℝ → D →L[ℝ] H}
    (hG : Continuous G) (b : J → D) (t : ℝ) (u : H) (j : J) :
    Continuous (sourceWaveform E G b t u j) := by
  unfold sourceWaveform frameTransition
  exact (continuous_const : Continuous (fun _ : ℝ => u)).inner
    ((continuous_const.mul E.backwardContinuous).clm_apply (hG.clm_apply continuous_const))

/-- Time kernels of a spatial test vector against a finite-dimensional white-noise channel. -/
noncomputable def sourceKernel (E : ContinuousFrame F T) {G : ℝ → D →L[ℝ] H}
    (hG : Continuous G) (b : J → D) (hT : 0 ≤ T) (t s : ℝ) (u : H) (j : J) :
    Lp ℝ 2 (timeMeasure T) :=
  windowKernel hT (sourceWaveform E G b t u j) (continuous_sourceWaveform E hG b t u j) 0 s

/-- The true propagated initial state plus the actual process noise. -/
noncomputable def linearGaussianState (E : ContinuousFrame F T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T) (t : ℝ) (u : H) :
    Lp ℝ 2 P :=
  X0 ((E.forward t).adjoint u) + noiseIntegralSum hW hT (sourceKernel E hG b hT t t u)

/-- True stochastic error, including the oppositely signed observation noise. -/
noncomputable def linearGaussianError (E : ContinuousFrame F T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hT : 0 ≤ T) (t : ℝ) (u : H) : Lp ℝ 2 P :=
  linearGaussianState E X0 hG b hW hT t u -
    noiseIntegralSum hN hT (sourceKernel E hL c hT t t u)

theorem process_pairing_orthonormal (b : OrthonormalBasis J ℝ D)
    (G₁ G₂ : D →L[ℝ] H) (u v : H) :
    (∑ j, ⟪u,G₁ (b j)⟫_ℝ * ⟪v,G₂ (b j)⟫_ℝ) =
      ⟪u,G₁ (G₂.adjoint v)⟫_ℝ := by
  rw [← adjoint_inner_left]
  rw [← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjoint_inner_left,adjoint_inner_right,real_inner_comm v (G₂ (b j))]

omit [IsProbabilityMeasure P] in
theorem initialCovariance_pairing (X0 : H →L[ℝ] Lp ℝ 2 P) (u v : H) :
    ⟪X0 u,X0 v⟫_ℝ = ⟪u,initialCovariance X0 v⟫_ℝ := by
  exact (X0.adjoint_inner_right u (X0 v)).symm

set_option maxHeartbeats 1800000 in
-- Expand the actual nested Wiener covariance and reassemble the orthonormal process channels.
theorem linearGaussianError_state_inner
    (E : ContinuousFrame F T) (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : OrthonormalBasis J ℝ D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hWW : ∀ j k, j ≠ k → ∀ s r : Horizon T, W j (brownianTime s) ⟂ᵢ[P] W k (brownianTime r))
    (hWN : ∀ j k (s r : Horizon T), W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r))
    (hXW : ∀ v j (s : Horizon T), ⟪X0 v,brownianLp (hW j) (brownianTime s)⟫_ℝ = 0)
    (hXN : ∀ v k (s : Horizon T), ⟪X0 v,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0)
    (hT : 0 ≤ T) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (u v : H) :
    ⟪linearGaussianError E X0 hG hL b c hW hN hT t u,
      linearGaussianState B X0 hG b hW hT s v⟫_ℝ =
        ⟪u,(frameTransition E t s *
          mixedCovariance E B (fun r => processGram (G r)) (initialCovariance X0) s) v⟫_ℝ := by
  let KW := sourceKernel E hG b hT t t u
  let KY := sourceKernel E hL c hT t t u
  let IW := sourceKernel B hG b hT s s v
  let x := (E.forward t).adjoint u
  let y := (B.forward s).adjoint v
  change ⟪X0 x + noiseIntegralSum hW hT KW - noiseIntegralSum hN hT KY,
    X0 y + noiseIntegralSum hW hT IW⟫_ℝ = _
  have h₁ := noiseIntegralSum_initial_orthogonal hW hT (X0 x) (hXW x) IW
  have h₂ := noiseIntegralSum_initial_orthogonal hW hT (X0 y) (hXW y) KW
  have h₃ := noiseIntegralSum_initial_orthogonal hN hT (X0 y) (hXN y) KY
  have h₄ := noiseIntegralSum_indep hW hN hT IW KY hWN
  rw [real_inner_comm] at h₂ h₃ h₄
  simp only [inner_sub_left,inner_add_left,inner_add_right,h₁,h₂,h₃,h₄,
    add_zero,zero_add,sub_zero,noiseIntegralSum_inner hW hT KW IW hWW]
  have hpair (j : J) : ⟪KW j,IW j⟫_ℝ =
      ∫ r in 0..s, sourceWaveform E G b t u j r * sourceWaveform B G b s v j r := by
    exact windowKernel_nested_pairing hT hs hst ht _ _
      (continuous_sourceWaveform E hG b t u j) (continuous_sourceWaveform B hG b s v j)
  have hInt : (∑ j, ⟪KW j,IW j⟫_ℝ) =
      ∫ r in 0..s, ⟪u,(frameTransition E t r * processGram (G r) *
        star (frameTransition B s r)) v⟫_ℝ := by
    simp_rw [hpair]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro r _
      dsimp only [sourceWaveform]
      let G₁ := (frameTransition E t r).comp (G r)
      let G₂ := (frameTransition B s r).comp (G r)
      change (∑ j, ⟪u,G₁ (b j)⟫_ℝ * ⟪v,G₂ (b j)⟫_ℝ) = _
      rw [process_pairing_orthonormal b G₁ G₂ u v]
      change ⟪u,((frameTransition E t r).comp (G r))
        (((frameTransition B s r).comp (G r)).adjoint v)⟫_ℝ = _
      rw [adjoint_comp]
      rfl
    · intro j _
      exact ((continuous_sourceWaveform E hG b t u j).mul
        (continuous_sourceWaveform B hG b s v j)).intervalIntegrable _ _
  rw [initialCovariance_pairing,hInt]
  have hQ : Continuous (fun r => processGram (G r)) := hG.clm_comp (adjoint.continuous.comp hG)
  rw [mixedCovariance_Duhamel E B hQ]
  let D (M : H →L[ℝ] H) := ⟪u,(frameTransition E t s * M) v⟫_ℝ
  let C : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (((apply ℝ H v)).comp (ContinuousLinearMap.mul ℝ _ (frameTransition E t s)))
  have hc (M : H →L[ℝ] H) : C M = D M := rfl
  change _ = C (_ + _)
  rw [map_add]
  congr 1
  · change ⟪(E.forward t).adjoint u,initialCovariance X0 ((B.forward s).adjoint v)⟫_ℝ =
      ⟪u,(frameTransition E t s * (E.forward s * initialCovariance X0 *
        star (B.forward s))) v⟫_ℝ
    rw [← adjoint_inner_right]
    have he : frameTransition E t s * (E.forward s * initialCovariance X0 *
        star (B.forward s)) = E.forward t * initialCovariance X0 * star (B.forward s) := by
      rw [← mul_assoc, ← mul_assoc,frameTransition_forward E ⟨hs,hst.trans ht⟩]
    rw [he,adjoint_adjoint]
    rfl
  · have hf : Continuous (fun r => (E.forward s * E.backward r) * processGram (G r) *
        star (B.forward s * B.backward r)) :=
      ((continuous_const.mul E.backwardContinuous).mul hQ).mul
        (continuous_const.mul B.backwardContinuous).star
    rw [← C.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [hc]
    have he : frameTransition E t s * (frameTransition E s r * processGram (G r) *
        star (frameTransition B s r)) = frameTransition E t r * processGram (G r) *
        star (frameTransition B s r) := by
      rw [← mul_assoc,← mul_assoc,frameTransition_comp E ⟨hs,hst.trans ht⟩]
    change _ = ⟪u,(frameTransition E t s *
      (frameTransition E s r * processGram (G r) * star (frameTransition B s r))) v⟫_ℝ
    rw [he]

end LowRankFiltering
