import LowRankFiltering.GaussianInputFamilies
import LowRankFiltering.ObservationCrossCovariance

/-! # The actual stochastic variables remain in the joint centered Gaussian source span -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H D Y J K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

omit [IsProbabilityMeasure P] in
theorem noiseIntegralSum_mem_closedSubmodule (U : Submodule ℝ (Lp ℝ 2 P))
    (hU : IsClosed (U : Set (Lp ℝ 2 P)))
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    (h : ∀ j (s : Horizon T), brownianLp (hW j) (brownianTime s) ∈ U)
    (f : J → Lp ℝ 2 (timeMeasure T)) :
    noiseIntegralSum hW hT f ∈ U := by
  unfold noiseIntegralSum
  exact U.sum_mem (fun j _ => wienerIntegral_mem_closedSubmodule U hU (hW j) hT (h j) (f j))

omit [IsProbabilityMeasure P] in
theorem linearGaussianState_mem_closedSubmodule (U : Submodule ℝ (Lp ℝ 2 P))
    (hU : IsClosed (U : Set (Lp ℝ 2 P)))
    (B : ContinuousFrame A T) (X0 : H →L[ℝ] Lp ℝ 2 P)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) (b : J → D)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hT : 0 ≤ T)
    (hX : ∀ u, X0 u ∈ U)
    (h : ∀ j (s : Horizon T), brownianLp (hW j) (brownianTime s) ∈ U)
    (t : ℝ) (u : H) : linearGaussianState B X0 hG b hW hT t u ∈ U := by
  unfold linearGaussianState
  exact U.add_mem (hX _) (noiseIntegralSum_mem_closedSubmodule U hU hW hT h _)

set_option maxHeartbeats 1400000 in
-- Linear transformations and the closed-source-integral argument preserve joint Gaussianity.
theorem linearGaussianData_joint
    (E : ContinuousFrame F T) (B : ContinuousFrame A T)
    (X0 : H →L[ℝ] Lp ℝ 2 P) (Xraw : H → Ω → ℝ) (hX : IsGaussianProcess Xraw P)
    (hEq : ∀ u, Xraw u =ᵐ[P] (X0 u : Ω → ℝ))
    (hX0 : ∀ u, ∫ ω, X0 u ω ∂P = 0)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {L : ℝ → Y →L[ℝ] H} (hL : Continuous L)
    (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    (hT : 0 ≤ T) {C : ℝ → H →L[ℝ] Y} (hC : Continuous C)
    (u : H) :
    let e := linearGaussianError E X0 hG hL b c hW hN hT T u
    let y := linearObservation B X0 hG b hW hT C c hN
    IsGaussianProcess (Sum.elim (fun _ : Unit => (e : Ω → ℝ))
      (fun p => (y p : Ω → ℝ))) P ∧
        ∫ ω, e ω ∂P = 0 := by
  let e := linearGaussianError E X0 hG hL b c hW hN hT T u
  let y := linearObservation B X0 hG b hW hT C c hN
  let S := gaussianLpSources (T := T) (fun v => X0 v) hW hN
  let U := gaussianSourceSpan S
  have hU : IsClosed (U : Set (Lp ℝ 2 P)) := Submodule.isClosed_topologicalClosure _
  have hXmem (v : H) : X0 v ∈ U :=
    mem_gaussianSourceSpan S ⟨.inl (),v⟩
  have hWmem (j : J) (s : Horizon T) : brownianLp (hW j) (brownianTime s) ∈ U :=
    mem_gaussianSourceSpan S ⟨.inr (.inl j),s⟩
  have hNmem (k : K) (s : Horizon T) : brownianLp (hN k) (brownianTime s) ∈ U :=
    mem_gaussianSourceSpan S ⟨.inr (.inr k),s⟩
  have hE : e ∈ U := U.sub_mem
    (linearGaussianState_mem_closedSubmodule U hU E X0 hG b hW hT hXmem hWmem _ _)
    (noiseIntegralSum_mem_closedSubmodule U hU hN hT hNmem _)
  have hY (p : K × Horizon T) : y p ∈ U := by
    let d := linearObservationDrift B X0 hG b hW hT C c p.1
    have hD : IntervalIntegrable d volume 0 p.2.val := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le p.2.property.1]
      exact (continuousOn_linearObservationDrift B X0 hG b hW hT hC c p.1).mono
        (Icc_subset_Icc le_rfl p.2.property.2)
    change (∫ r in 0..p.2.val, d r) + brownianLp (hN p.1) (brownianTime p.2) ∈ U
    apply U.add_mem _ (hNmem p.1 p.2)
    refine intervalIntegral_mem_closedSubmodule U hU hD (fun r _ => ?_)
    exact linearGaussianState_mem_closedSubmodule U hU B X0 hG b hW hT hXmem hWmem _ _
  have hGSource : IsGaussianProcess (fun p => (S p : Ω → ℝ)) P :=
    gaussianLpSources_joint (fun v => X0 v) Xraw hX hEq hW hN hI
  have hMSource : ∀ p, ∫ ω, S p ω ∂P = 0 :=
    gaussianLpSources_centered (fun v => X0 v) hX0 hW hN hT
  have hLaw : ∀ a ∈ U, P.map (a : Ω → ℝ) = gaussianReal 0 (‖a‖ ^ 2).toNNReal :=
    fun a ha => gaussianSourceSpan_law S hGSource hMSource ha
  have hGActual : IsGaussianProcess (fun p => ((Sum.elim (fun _ : Unit => e) y p :
      Lp ℝ 2 P) : Ω → ℝ)) P := by
    apply gaussianProcess_of_gaussian_subspace U
    · intro p
      rcases p with a|p
      · exact hE
      · exact hY p
    · exact fun a ha => gaussian_of_centeredGaussian (hLaw a ha)
  constructor
  · apply hGActual.congr
    intro p
    cases p <;> exact .rfl
  · have hHas : HasLaw (e : Ω → ℝ) (gaussianReal 0 (‖e‖ ^ 2).toNNReal) P :=
      ⟨(Lp.stronglyMeasurable e).measurable.aemeasurable,hLaw e hE⟩
    rw [hHas.integral_eq,integral_id_gaussianReal]

end LowRankFiltering
