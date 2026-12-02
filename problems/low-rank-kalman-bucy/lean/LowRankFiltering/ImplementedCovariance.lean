import LowRankFiltering.GeneralGaussianState

/-! # Exact actual covariance for an arbitrary deterministic gain -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H D Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {J K : Type*} [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {F : ℝ → H →L[ℝ] H} {T : ℝ}

omit [CompleteSpace D] [CompleteSpace Y] in
theorem linearGaussianError_centered (E : ContinuousFrame F T) (X0 : H →L[ℝ] Lp ℝ 2 P)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hX : ∀ u, ∫ ω, X0 u ω ∂P = 0) (hT : 0 ≤ T) (t : ℝ) (u : H) :
    ∫ ω, linearGaussianError E X0 hG hL b c hW hN hT t u ω ∂P = 0 := by
  let X := X0 ((E.forward t).adjoint u)
  let Y := noiseIntegralSum hW hT (sourceKernel E hG b hT t t u)
  let Z := noiseIntegralSum hN hT (sourceKernel E hL c hT t t u)
  change (∫ ω, (X+Y-Z : Lp ℝ 2 P) ω ∂P) = 0
  have he : (X+Y-Z : Lp ℝ 2 P) =ᵐ[P] (fun ω => X ω + Y ω-Z ω) := by
    filter_upwards [Lp.coeFn_sub (X+Y) Z,Lp.coeFn_add X Y] with ω h₁ h₂
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply]
  have hA (a : Lp ℝ 2 P) : Integrable a P := (Lp.memLp a).integrable (by norm_num)
  rw [integral_congr_ae he,MeasureTheory.integral_sub,
    MeasureTheory.integral_add (hA X) (hA Y),
    show (∫ ω, X ω ∂P) = 0 from hX _, show (∫ ω, Y ω ∂P) = 0 from
      noiseIntegralSum_centered hW hT _, show (∫ ω, Z ω ∂P) = 0 from
      noiseIntegralSum_centered hN hT _]
  · norm_num
  · exact (hA X).add (hA Y)
  · exact hA Z

set_option maxHeartbeats 2200000 in
-- Reassemble the separate actual measurement noise channels as a second positive Gram term.
theorem noiseIntegralSum_endogenous_inner (E : ContinuousFrame F T)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L) (c : OrthonormalBasis K ℝ Y)
    (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hNN : ∀ k l, k ≠ l → ∀ s r : Horizon T, N k (brownianTime s) ⟂ᵢ[P] N l (brownianTime r))
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) (u v : H) :
    ⟪noiseIntegralSum hN hT (sourceKernel E hL c hT t t u),
      noiseIntegralSum hN hT (sourceKernel E hL c hT t t v)⟫_ℝ =
      ⟪u,mixedCovariance E E (fun r => processGram (L r)) 0 t v⟫_ℝ := by
  let Q (r : ℝ) := processGram (L r)
  have hQ : Continuous Q := hL.clm_comp (adjoint.continuous.comp hL)
  rw [noiseIntegralSum_inner hN hT _ _ hNN, mixedCovariance_Duhamel E E hQ]
  simp only [mul_zero,zero_mul,zero_add]
  let Z : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (apply ℝ H v)
  let G (r : ℝ) := (E.forward t * E.backward r) * Q r * star (E.forward t * E.backward r)
  have hG : Continuous G :=
    ((continuous_const.mul E.backwardContinuous).mul hQ).mul
      (continuous_const.mul E.backwardContinuous).star
  change _ = Z (∫ r in 0..t, G r)
  rw [← Z.intervalIntegral_comp_comm (hG.intervalIntegrable _ _)]
  have hpair (j : K) : ⟪sourceKernel E hL c hT t t u j,sourceKernel E hL c hT t t v j⟫_ℝ =
      ∫ r in 0..t, sourceWaveform E L c t u j r * sourceWaveform E L c t v j r := by
    exact windowKernel_nested_pairing hT ht.1 le_rfl ht.2 _ _ _ _
  simp_rw [hpair]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro r _
    let M := (frameTransition E t r).comp (L r)
    change (∑ j, ⟪u,M (c j)⟫_ℝ * ⟪v,M (c j)⟫_ℝ) = Z (G r)
    rw [process_pairing_orthonormal c M M u v]
    have hAdj : M.adjoint = (L r).adjoint.comp (frameTransition E t r).adjoint :=
      adjoint_comp _ _
    rw [hAdj]
    rfl
  · intro j _
    exact ((continuous_sourceWaveform E hL c t u j).mul
      (continuous_sourceWaveform E hL c t v j)).intervalIntegrable _ _

theorem mixedCovariance_add_forcing (E : ContinuousFrame F T)
    {Q R : ℝ → H →L[ℝ] H} (hQ : Continuous Q) (hR : Continuous R)
    (P₀ : H →L[ℝ] H) (t : ℝ) :
    mixedCovariance E E (fun s => Q s + R s) P₀ t =
      mixedCovariance E E Q P₀ t + mixedCovariance E E R 0 t := by
  have hQ' : Continuous (fun r => E.backward r * Q r * star (E.backward r)) :=
    (E.backwardContinuous.mul hQ).mul E.backwardContinuous.star
  have hR' : Continuous (fun r => E.backward r * R r * star (E.backward r)) :=
    (E.backwardContinuous.mul hR).mul E.backwardContinuous.star
  unfold mixedCovariance
  simp_rw [mul_add,add_mul]
  rw [intervalIntegral.integral_add (hQ'.intervalIntegrable _ _) (hR'.intervalIntegrable _ _)]
  simp [mul_add,add_mul]
  abel

set_option maxHeartbeats 2400000 in
-- The implemented covariance is derived from both actual independent noise channels.
theorem actual_implementedCovariance_eq_convolution
    (E : ContinuousFrame F T) (X0 : H →L[ℝ] Lp ℝ 2 P)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : OrthonormalBasis J ℝ D) (c : OrthonormalBasis K ℝ Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hWW : ∀ j k, j ≠ k → ∀ s r : Horizon T, W j (brownianTime s) ⟂ᵢ[P] W k (brownianTime r))
    (hNN : ∀ k l, k ≠ l → ∀ s r : Horizon T, N k (brownianTime s) ⟂ᵢ[P] N l (brownianTime r))
    (hWN : ∀ j k (s r : Horizon T), W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r))
    (hXW : ∀ v j (s : Horizon T), ⟪X0 v,brownianLp (hW j) (brownianTime s)⟫_ℝ = 0)
    (hXN : ∀ v k (s : Horizon T), ⟪X0 v,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0)
    (hX : ∀ u, ∫ ω, X0 u ω ∂P = 0) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) (u v : H) :
    covariance (linearGaussianError E X0 hG hL b c hW hN hT t u : Ω → ℝ)
      (linearGaussianError E X0 hG hL b c hW hN hT t v : Ω → ℝ) P =
      ⟪u,mixedCovariance E E (fun s => processGram (G s) + processGram (L s))
        (initialCovariance X0) t v⟫_ℝ := by
  let e := linearGaussianError E X0 hG hL b c hW hN hT t
  let y (z : H) := noiseIntegralSum hN hT (sourceKernel E hL c hT t t z)
  have hmean (z : H) : ∫ ω, e z ω ∂P = 0 :=
    linearGaussianError_centered E X0 hG hL b c hW hN hX hT t z
  change covariance (e u : Ω → ℝ) (e v : Ω → ℝ) P = _
  rw [covariance_eq_inner_of_centered _ _ (hmean u) (hmean v)]
  change ⟪e u,linearGaussianState E X0 hG b hW hT t v-y v⟫_ℝ = _
  rw [inner_sub_right,linearGaussianError_state_inner E E X0 hG hL b c hW hN hWW hWN
    hXW hXN hT ht.1 le_rfl ht.2,frameTransition,E.inverse t ht,one_mul]
  have hy : ⟪e u,y v⟫_ℝ =
      -⟪u,mixedCovariance E E (fun r => processGram (L r)) 0 t v⟫_ℝ := by
    change ⟪X0 ((E.forward t).adjoint u) +
      noiseIntegralSum hW hT (sourceKernel E hG b hT t t u) - y u,y v⟫_ℝ = _
    rw [inner_sub_left,inner_add_left,noiseIntegralSum_initial_orthogonal hN hT _ (hXN _),
      noiseIntegralSum_indep hW hN hT _ _ hWN,zero_add,zero_sub]
    rw [noiseIntegralSum_endogenous_inner E hL c hN hNN hT ht]
  have hQ : Continuous (fun r => processGram (G r)) :=
    hG.clm_comp (adjoint.continuous.comp hG)
  have hLQ : Continuous (fun r => processGram (L r)) :=
    hL.clm_comp (adjoint.continuous.comp hL)
  rw [hy,sub_neg_eq_add,mixedCovariance_add_forcing E hQ hLQ]
  change _ = ⟪u,mixedCovariance E E (fun r => processGram (G r)) (initialCovariance X0) t v +
    mixedCovariance E E (fun r => processGram (L r)) 0 t v⟫_ℝ
  rw [inner_add_right]

end LowRankFiltering
