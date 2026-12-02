import LowRankFiltering.ResidualFromCovariances

/-! # The general finite-horizon filtering result on the actual Gaussian model -/

namespace LowRankFiltering

open LowRankFiltering ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

noncomputable def intervalNormSup {E : Type*} [Norm E] (T : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun t => ‖f t‖) '' Icc 0 T)

theorem intervalNormSup_bound {E : Type*} [Norm E] {T : ℝ} {f : ℝ → E}
    (h : BddAbove ((fun t => ‖f t‖) '' Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ intervalNormSup T f := le_csSup h ⟨t,ht,rfl⟩

theorem intervalNormSup_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → E} (h : BddAbove ((fun t => ‖f t‖) '' Icc 0 T)) :
    0 ≤ intervalNormSup T f :=
  (norm_nonneg (f 0)).trans (intervalNormSup_bound h ⟨le_rfl,hT⟩)

theorem intervalNormSup_le_of_pointwise {E : Type*} [Norm E] {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → E} {c : ℝ} (h : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ c) :
    intervalNormSup T f ≤ c := by
  apply csSup_le
  · exact ⟨‖f 0‖,0,⟨le_rfl,hT⟩,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact h t ht

noncomputable def clipTime (T t : ℝ) : ℝ := max 0 (min t T)

theorem continuous_clipTime (T : ℝ) : Continuous (clipTime T) := by
  unfold clipTime
  fun_prop

theorem clipTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clipTime T t ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩

theorem clipTime_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clipTime T t = t := by
  unfold clipTime
  rw [min_eq_left ht.2,max_eq_right ht.1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H D Y J K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 5000000 in
-- Bind every equation to the original stochastic process and the exact finite supremum bounds.
/-- The complete finite-horizon certificate for the actual optimal and implemented covariances. -/
theorem exact_actual_filtering_certificate
    (A X : ℝ → H →L[ℝ] H) (G : ℝ → D →L[ℝ] H) (C : ℝ → H →L[ℝ] Y)
    {T M α : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hC : ContinuousOn C (Icc 0 T)) (hX : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ X t)
    (hXX : ∀ t ∈ Icc 0 T, IsSelfAdjoint (X t))
    (X0 : H →L[ℝ] Lp ℝ 2 P) (Xraw : H → Ω → ℝ) (hXlaw : IsGaussianProcess Xraw P)
    (hEq : ∀ u, Xraw u =ᵐ[P] (X0 u : Ω → ℝ))
    (hX0 : ∀ u, ∫ ω, X0 u ω ∂P = 0)
    (b : OrthonormalBasis J ℝ D) (c : OrthonormalBasis K ℝ Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    (sol : FundamentalSolution (fun t => -(A t - X t * measurementGram (C t))) 0 T)
    (hM : 1 ≤ M) (hα : 0 < α)
    (hStab : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t,
      ‖sol.propagator t s‖ ≤ M * Real.exp (-α * (t - s)))
    (hRes : BddAbove ((fun t => ‖residualOfLift A X (fun s => processGram (G s))
       (fun s => measurementGram (C s)) t‖) '' Icc 0 T))
    (hSmall : 4 * (expWindowMass M α T * intervalNormSup T (fun t => measurementGram (C t))) *
      (M ^ 2 * ‖X 0 - initialCovariance X0‖ +
        expWindowMass M α T * intervalNormSup T
          (residualOfLift A X (fun s => processGram (G s)) (fun s => measurementGram (C s)))) < 1) :
    let μ := expWindowMass M α T
    let h := M ^ 2 * ‖X 0 - initialCovariance X0‖ + μ * intervalNormSup T
      (residualOfLift A X (fun s => processGram (G s)) (fun s => measurementGram (C s)))
    let b₀ := μ * intervalNormSup T (fun t => measurementGram (C t))
    let r := 2 * h / (1 + Real.sqrt (1 - 4 * b₀ * h))
    let A' := A ∘ clipTime T
    let G' := G ∘ clipTime T
    let C' := C ∘ clipTime T
    let X' := X ∘ clipTime T
    let hG' : Continuous G' := hG.comp_continuous (continuous_clipTime T) (clipTime_mem hT)
    let K' (t : ℝ) := (X' t).comp (C' t).adjoint
    let hX' : Continuous X' := ContinuousOn.comp_continuous
      (fun t ht => (hX t ht).continuousAt.continuousWithinAt)
      (continuous_clipTime T) (clipTime_mem hT)
    let hK' : Continuous K' := hX'.clm_comp
      (adjoint.continuous.comp (hC.comp_continuous (continuous_clipTime T) (clipTime_mem hT)))
    ∃ (B : ContinuousFrame A' T) (E : ContinuousFrame (fun t => A' t - (K' t).comp (C' t)) T)
      (Popt V : ℝ → H →L[ℝ] H),
      Popt 0 = initialCovariance X0 ∧ V 0 = initialCovariance X0 ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T) (u v : H),
        let B' := B.restrict ht.2
        let y := linearObservation B' X0 hG' b hW ht.1 C' c hN
        let x := linearGaussianState B' X0 hG' b hW ht.1 t
        covariance (conditionalL2Error y (x u) : Ω → ℝ)
          (conditionalL2Error y (x v) : Ω → ℝ) P = ⟪u,Popt t v⟫_ℝ ∧
        covariance (linearGaussianError E X0 hG' hK' b c hW hN hT t u : Ω → ℝ)
          (linearGaussianError E X0 hG' hK' b c hW hN hT t v : Ω → ℝ) P =
            ⟪u,V t v⟫_ℝ) ∧
      intervalNormSup T (fun t => X t - Popt t) ≤ r ∧
      (∀ t ∈ Icc 0 T, (V t - Popt t).IsPositive) ∧
      intervalNormSup T (fun t => V t - Popt t) ≤ μ * intervalNormSup T C ^ 2 * r ^ 2 := by
  dsimp only
  let Q (t : ℝ) := processGram (G t)
  let S (t : ℝ) := measurementGram (C t)
  let A' := A ∘ clipTime T
  let G' := G ∘ clipTime T
  let C' := C ∘ clipTime T
  let X' := X ∘ clipTime T
  let K' (t : ℝ) := (X' t).comp (C' t).adjoint
  let F' (t : ℝ) := A' t - (K' t).comp (C' t)
  have hA' := hA.comp_continuous (continuous_clipTime T) (clipTime_mem hT)
  have hG' := hG.comp_continuous (continuous_clipTime T) (clipTime_mem hT)
  have hC' := hC.comp_continuous (continuous_clipTime T) (clipTime_mem hT)
  have hXc : ContinuousOn X (Icc 0 T) :=
    fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hX' := hXc.comp_continuous (continuous_clipTime T) (clipTime_mem hT)
  have hK' : Continuous K' := hX'.clm_comp (adjoint.continuous.comp hC')
  have hF' : Continuous F' := hA'.sub (hK'.clm_comp hC')
  obtain ⟨B⟩ := exists_continuousFrame A' hA' hT
  obtain ⟨E⟩ := exists_continuousFrame F' hF' hT
  obtain ⟨R,hR0,hR,hOpt⟩ := exists_actual_optimalCovariance B hA' X0 Xraw hXlaw
    hEq hX0 hG' hC' b c hW hN hI hT
  let Q' (t : ℝ) := processGram (G' t) + processGram (K' t)
  have hQ' : Continuous Q' := (hG'.clm_comp (adjoint.continuous.comp hG')).add
    (hK'.clm_comp (adjoint.continuous.comp hK'))
  let V := mixedCovariance E E Q' (initialCovariance X0)
  have hV0 : V 0 = initialCovariance X0 := mixedCovariance_zero E E Q' _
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
  refine ⟨B,E,R,V,hR0,hV0,?_,?_⟩
  · intro t ht u v
    exact ⟨hOpt t ht u v,
      actual_implementedCovariance_eq_convolution E X0 hG' hK' b c hW hN
        hWW hNN hWN hXW hXN hX0 hT ht u v⟩
  have hcS : ContinuousOn S (Icc 0 T) :=
    (adjoint.continuous.comp_continuousOn hC).clm_comp hC
  have hcQ : ContinuousOn Q (Icc 0 T) :=
    hG.clm_comp (adjoint.continuous.comp_continuousOn hG)
  have hsB : BddAbove ((fun t => ‖S t‖) '' Icc 0 T) := by
    obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn hcS
    exact ⟨M,by rintro _ ⟨t,ht,rfl⟩; exact h t ht⟩
  have hcB : BddAbove ((fun t => ‖C t‖) '' Icc 0 T) := by
    obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
    exact ⟨M,by rintro _ ⟨t,ht,rfl⟩; exact h t ht⟩
  have hP' (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt R (A t * R t + R t * star (A t) + Q t - R t * S t * R t) t := by
    simpa only [A',C',G',Function.comp_apply,clipTime_of_mem ht,star_eq_adjoint,Q,S]
      using (hR t ht).2
  have hV' (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt V ((A t - X t * S t) * V t + V t * star (A t - X t * S t) +
        Q t + processGram ((X t).comp (C t).adjoint)) t := by
    have h := mixedCovariance_derivative E E hQ' (initialCovariance X0) ht
    have hf : F' t = A t - X t * S t := by
      simp only [F',K',A',C',X',Function.comp_apply,clipTime_of_mem ht]
      rfl
    rw [hf] at h
    simpa only [V,Q',G',K',X',C',Function.comp_apply,clipTime_of_mem ht,Q,add_assoc]
      using h
  have hSmall' :
      4 * (expWindowMass M α T * intervalNormSup T S) *
        (M ^ 2 * ‖X 0 - R 0‖ + expWindowMass M α T *
          intervalNormSup T (residualOfLift A X Q S)) < 1 := by
    rw [hR0]
    exact hSmall
  have hCertificate := residualFromCovariances_exact A X R V Q C hT hA hcQ hC hX hXX
    (fun t ht => (hR t ht).1) hP' hV' sol hM hα (intervalNormSup_nonneg hT hRes)
    (intervalNormSup_nonneg hT hsB) hStab
    (fun t ht => intervalNormSup_bound hRes ht)
    (fun t ht => intervalNormSup_bound hsB ht)
    (fun t ht => intervalNormSup_bound hcB ht) hSmall'
  rw [hR0] at hCertificate
  have hE := hCertificate.2 hV0
  exact ⟨intervalNormSup_le_of_pointwise hT hCertificate.1,
    fun t ht => (hE t ht).1,intervalNormSup_le_of_pointwise hT (fun t ht => (hE t ht).2)⟩

end LowRankFiltering
