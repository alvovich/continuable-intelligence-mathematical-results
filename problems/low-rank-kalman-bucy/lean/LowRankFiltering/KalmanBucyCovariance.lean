import LowRankFiltering.LinearGaussianSpan
import LowRankFiltering.ObservationCausality

/-! # The optimal covariance is the actual conditional covariance of the Gaussian model -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H D Y J K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

private theorem covariance_eq_inner_of_first_centered (x y : Lp ℝ 2 P)
    (hx : ∫ ω, x ω ∂P = 0) : covariance (x : Ω → ℝ) (y : Ω → ℝ) P = ⟪x,y⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp x) (Lp.memLp y),L2.inner_def,hx]
  simp only [Real.inner_apply,Pi.mul_apply,zero_mul,sub_zero]

/-- The actual residual of the mean-square estimator built from the complete observation past. -/
noncomputable def conditionalL2Error {I : Type*} (y : I → Lp ℝ 2 P) (x : Lp ℝ 2 P) :
    Lp ℝ 2 P := x - condExpL2 ℝ ℝ (gaussianObservationHistory_le y) x

set_option maxHeartbeats 3000000 in
-- Compose the actual noisy-observation orthogonality, causality, and joint Gaussianity proofs.
/-- The positive Riccati trajectory has the actual optimal conditional covariance. -/
theorem actual_conditionalCovariance_eq_Riccati
    (E : ContinuousFrame F T) (B : ContinuousFrame A T) (hA : Continuous A) (hF' : Continuous F)
    (X0 : H →L[ℝ] Lp ℝ 2 P) (Xraw : H → Ω → ℝ) (hX : IsGaussianProcess Xraw P)
    (hEq : ∀ u, Xraw u =ᵐ[P] (X0 u : Ω → ℝ))
    (hX0 : ∀ u, ∫ ω, X0 u ω ∂P = 0)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : OrthonormalBasis J ℝ D) (c : OrthonormalBasis K ℝ Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    (hT : 0 ≤ T) {C : ℝ → H →L[ℝ] Y} (hC : Continuous C)
    (R : ℝ → H →L[ℝ] H) (h₀ : R 0 = initialCovariance X0)
    (hF : ∀ r ∈ Icc 0 T, F r = A r - R r * measurementGram (C r))
    (hGain : ∀ r ∈ Icc 0 T, L r = (R r).comp (C r).adjoint)
    (hR : ∀ r ∈ Icc 0 T, HasDerivAt R (A r * R r + R r * (A r).adjoint +
      processGram (G r) - R r * measurementGram (C r) * R r) r)
    (u v : H) :
    let y := linearObservation B X0 hG b hW hT C c hN
    let x := linearGaussianState B X0 hG b hW hT T
    covariance (conditionalL2Error y (x u) : Ω → ℝ) (conditionalL2Error y (x v) : Ω → ℝ) P =
      ⟪u,R T v⟫_ℝ := by
  let y := linearObservation B X0 hG b hW hT C c hN
  let x := linearGaussianState B X0 hG b hW hT T
  let e := linearGaussianError E X0 hG hL b c hW hN hT T
  let M := lpMeas ℝ ℝ (gaussianObservationHistory y) 2 P
  let : Fact (gaussianObservationHistory y ≤ ‹MeasurableSpace Ω›) :=
    ⟨gaussianObservationHistory_le y⟩
  have hWW (j k : J) (hj : j ≠ k) (s r : Horizon T) :
      W j (brownianTime s) ⟂ᵢ[P] W k (brownianTime r) :=
    rawGaussianSources_indep_coords Xraw hI (i := .inr (.inl j)) (j := .inr (.inl k))
      (by simpa) s r
  have hNN (j k : K) (hj : j ≠ k) (s r : Horizon T) :
      N j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r) :=
    rawGaussianSources_indep_coords Xraw hI (i := .inr (.inr j)) (j := .inr (.inr k))
      (by simpa) s r
  have hWN (j : J) (k : K) (s r : Horizon T) :
      W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r) :=
    rawGaussianSources_indep_coords Xraw hI (i := .inr (.inl j)) (j := .inr (.inr k))
      (by simp) s r
  have hXW (z : H) (j : J) (s : Horizon T) :
      ⟪X0 z,brownianLp (hW j) (brownianTime s)⟫_ℝ = 0 := by
    apply initial_inner_brownian_of_indep (X0 z) (hW j) hT _ s
    intro r
    have hi : Xraw z ⟂ᵢ[P] W j (brownianTime r) :=
      rawGaussianSources_indep_coords Xraw hI (i := .inl ()) (j := .inr (.inl j))
        (by simp) z r
    exact hi.congr (hEq z) .rfl
  have hXN (z : H) (k : K) (s : Horizon T) :
      ⟪X0 z,brownianLp (hN k) (brownianTime s)⟫_ℝ = 0 := by
    apply initial_inner_brownian_of_indep (X0 z) (hN k) hT _ s
    intro r
    have hi : Xraw z ⟂ᵢ[P] N k (brownianTime r) :=
      rawGaussianSources_indep_coords Xraw hI (i := .inl ()) (j := .inr (.inr k))
        (by simp) z r
    exact hi.congr (hEq z) .rfl
  have hM (z : H) : x z-e z ∈ M := by
    apply linearGaussianEstimate_past_measurable E B hA hF' X0 hG hL b c hW hN hT hC _ z
    intro s hs
    rw [hF s hs,hGain s hs]
    rfl
  have hJoint (z : H) := linearGaussianData_joint E B X0 Xraw hX hEq hX0 hG hL b c
    hW hN hI hT hC z
  have hMean (z : H) : (∫ ω, e z ω ∂P) = 0 := (hJoint z).2
  have hCov (z : H) (p : K × Horizon T) :
      covariance (e z : Ω → ℝ) (y p : Ω → ℝ) P = 0 := by
    rw [covariance_eq_inner_of_first_centered _ _ (hMean z)]
    exact linearGaussianError_observation_uncorrelated E B X0 hG hL b c hW hN hWW hNN hWN
      hXW hXN hT hC R h₀ hF hGain hR p.1 p.2 p.2.property.2 le_rfl z
  have he_proj (z : H) : M.starProjection (e z) = 0 :=
    centered_jointGaussian_condExpL2_zero y (e z) (hJoint z).1 (hMean z) (hCov z)
  have hCE (z : H) : conditionalL2Error y (x z) = e z := by
    have hx : x z = (x z - e z) + e z := by abel
    have hR : M.starProjection (x z) = x z - e z := by
      conv_lhs => rw [hx]
      rw [map_add,M.starProjection_eq_self_iff.mpr (hM z),he_proj,add_zero]
    change x z-M.starProjection (x z) = e z
    rw [hR]
    abel
  change covariance (conditionalL2Error y (x u) : Ω → ℝ)
    (conditionalL2Error y (x v) : Ω → ℝ) P = _
  rw [hCE u,hCE v,covariance_eq_inner_of_centered _ _ (hMean u) (hMean v)]
  have hOrth : ⟪e u,x v-e v⟫_ℝ = 0 := by
    have he' := M.starProjection_inner_eq_zero (e u) (x v-e v) (hM v)
    rwa [he_proj u,sub_zero] at he'
  have heX : ⟪e u,e v⟫_ℝ = ⟪e u,x v⟫_ℝ := by
    rw [inner_sub_right] at hOrth
    exact (sub_eq_zero.mp hOrth).symm
  rw [heX]
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  have hQ : Continuous (fun r => processGram (G r)) :=
    hG.clm_comp (adjoint.continuous.comp hG)
  change ⟪linearGaussianError E X0 hG hL b c hW hN hT T u,
    linearGaussianState B X0 hG b hW hT T v⟫_ℝ = _
  rw [linearGaussianError_state_inner E B X0 hG hL b c hW hN hWW hWN hXW hXN hT
    hT le_rfl le_rfl, mixedCovariance_is_Riccati E B C R (initialCovariance X0) hQ h₀ hF hR ht,
    frameTransition,E.inverse T ht,one_mul]

end LowRankFiltering
