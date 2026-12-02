import LowRankFiltering.KalmanBucyCovariance

/-! # The Riccati trajectory of the actual optimal covariance is constructed from the model -/

namespace LowRankFiltering

open LowRankFiltering ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

def ContinuousFrame.restrict {F : ℝ → E} {s T : ℝ}
    (B : ContinuousFrame F T) (h : s ≤ T) : ContinuousFrame F s where
  forward := B.forward
  backward := B.backward
  forwardContinuous := B.forwardContinuous
  backwardContinuous := B.backwardContinuous
  forwardZero := B.forwardZero
  inverse := fun r hr => B.inverse r ⟨hr.1,hr.2.trans h⟩
  inverse' := fun r hr => B.inverse' r ⟨hr.1,hr.2.trans h⟩
  derivative := fun r hr => B.derivative r ⟨hr.1,hr.2.trans h⟩
  derivative' := fun r hr => B.derivative' r ⟨hr.1,hr.2.trans h⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H D Y J K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A : ℝ → H →L[ℝ] H} {T : ℝ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [Fintype J] [Fintype K] in
theorem rawGaussianSources_indep_restrict (Xraw : H → Ω → ℝ)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    {t : ℝ} (ht : t ≤ T) :
    iIndepFun (fun i ω s => rawGaussianSources (T := t) Xraw W N i s ω) P := by
  let restr (i : Unit ⊕ (J ⊕ K)) :
      GaussianSourceIndex H J K t i → GaussianSourceIndex H J K T i :=
    match i with
    | .inl _ => id
    | .inr _ => fun s => ⟨s.val, s.property.1, s.property.2.trans ht⟩
  have h := hI.comp (fun i f s => f (restr i s))
    (fun i => measurable_pi_lambda _ (fun s => measurable_pi_apply (restr i s)))
  convert h using 1
  funext i ω s
  rcases i with u|j|k <;> rfl

set_option maxHeartbeats 3000000 in
-- Construct the optimal model from its Gaussian sources and evaluate it at every cut.
theorem exists_actual_optimalCovariance [IsProbabilityMeasure P]
    (B : ContinuousFrame A T) (hA : Continuous A)
    (X0 : H →L[ℝ] Lp ℝ 2 P) (Xraw : H → Ω → ℝ) (hX : IsGaussianProcess Xraw P)
    (hEq : ∀ u, Xraw u =ᵐ[P] (X0 u : Ω → ℝ))
    (hX0 : ∀ u, ∫ ω, X0 u ω ∂P = 0)
    {G : ℝ → D →L[ℝ] H} (hG : Continuous G) {C : ℝ → H →L[ℝ] Y} (hC : Continuous C)
    (b : OrthonormalBasis J ℝ D) (c : OrthonormalBasis K ℝ Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    (hT : 0 ≤ T) :
    ∃ R : ℝ → H →L[ℝ] H, R 0 = initialCovariance X0 ∧
      (∀ t ∈ Icc 0 T, (R t).IsPositive ∧ HasDerivAt R
        (A t * R t + R t * (A t).adjoint + processGram (G t) -
          R t * measurementGram (C t) * R t) t) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T) (u v : H),
        let B' := B.restrict ht.2
        let y := linearObservation B' X0 hG b hW ht.1 C c hN
        let x := linearGaussianState B' X0 hG b hW ht.1 t
        covariance (conditionalL2Error y (x u) : Ω → ℝ)
          (conditionalL2Error y (x v) : Ω → ℝ) P = ⟪u,R t v⟫_ℝ := by
  let Q (t : ℝ) := processGram (G t)
  have hQ : Continuous Q := hG.clm_comp (adjoint.continuous.comp hG)
  have hQp (t : ℝ) (_ : t ∈ Icc 0 T) : (Q t).IsPositive :=
    isPositive_self_comp_adjoint (G t)
  have hXpos : (initialCovariance X0).IsPositive := isPositive_adjoint_comp_self X0
  obtain ⟨R,hR0,hR⟩ := exists_positiveCovarianceRiccati A Q C hA hQ hC
    (initialCovariance X0) hXpos hT hQp
  let clip (t : ℝ) := max 0 (min t T)
  have hclip : Continuous clip := by unfold clip; fun_prop
  have hc (t : ℝ) : clip t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
  have hid (t : ℝ) (ht : t ∈ Icc 0 T) : clip t = t := by
    unfold clip
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have hRc : ContinuousOn R (Icc 0 T) :=
    fun t ht => (hR t ht).2.continuousAt.continuousWithinAt
  let L (t : ℝ) := (R (clip t)).comp (C t).adjoint
  have hL : Continuous L := (hRc.comp_continuous hclip hc).clm_comp (adjoint.continuous.comp hC)
  let F (t : ℝ) := A t - (L t).comp (C t)
  have hF : Continuous F := hA.sub (hL.clm_comp hC)
  obtain ⟨E⟩ := exists_continuousFrame F hF hT
  refine ⟨R,hR0,hR,?_⟩
  intro t ht u v
  have hGain (s : ℝ) (hs : s ∈ Icc 0 t) : L s = (R s).comp (C s).adjoint := by
    unfold L
    rw [hid s ⟨hs.1,hs.2.trans ht.2⟩]
  have hF' (s : ℝ) (hs : s ∈ Icc 0 t) :
      F s = A s - R s * measurementGram (C s) := by
    unfold F
    rw [hGain s hs]
    rfl
  exact actual_conditionalCovariance_eq_Riccati (E.restrict ht.2) (B.restrict ht.2)
    hA hF X0 Xraw hX hEq hX0 hG hL b c hW hN (rawGaussianSources_indep_restrict Xraw hI ht.2)
    ht.1 hC R hR0 hF' hGain (fun s hs => (hR s ⟨hs.1,hs.2.trans ht.2⟩).2) u v

end LowRankFiltering
