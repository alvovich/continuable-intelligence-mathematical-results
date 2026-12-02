import LowRankFiltering.TimeKernelWindows

/-! # Covariance of the same source on two nested time windows -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

theorem windowKernel_nested_pairing {T s t : ℝ} (hT : 0 ≤ T)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ⟪windowKernel hT f hf 0 t,windowKernel hT g hg 0 s⟫_ℝ = ∫ r in 0..s, f r * g r := by
  rw [L2.inner_def,intervalIntegral.integral_of_le hs]
  have he : (fun r => ⟪windowKernel hT f hf 0 t r,windowKernel hT g hg 0 s r⟫_ℝ) =ᵐ[timeMeasure T]
      (Ioc 0 s).indicator (fun r => f r * g r) := by
    filter_upwards [windowKernel_coeFn hT f hf 0 t,windowKernel_coeFn hT g hg 0 s] with r h₁ h₂
    rw [Real.inner_apply,h₁,h₂]
    by_cases h : r ∈ Ioc 0 s
    · have hh : r ∈ Ioc 0 t := ⟨h.1,h.2.trans hst⟩
      simp [h,hh]
    · simp [h]
  rw [integral_congr_ae he,MeasureTheory.integral_indicator measurableSet_Ioc]
  change (∫ r in Ioc 0 s, f r * g r ∂volume.restrict (Icc 0 T)) = _
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc 0 s ⊆ Icc 0 T from fun _ hr => ⟨hr.1.le,hr.2.trans (hst.trans ht)⟩)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {J J' : Type*} [Fintype J] [Fintype J']
variable {W : J → ℝ≥0 → Ω → ℝ} {N : J' → ℝ≥0 → Ω → ℝ}
variable (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ j, IsPreBrownianReal (N j) P)
variable {T : ℝ} (hT : 0 ≤ T)

noncomputable def noiseIntegralSum (f : J → Lp ℝ 2 (timeMeasure T)) : Lp ℝ 2 P :=
  ∑ j, wienerIntegral (hW j) hT (f j)

theorem noiseIntegralSum_inner (f g : J → Lp ℝ 2 (timeMeasure T))
    (hI : ∀ j k, j ≠ k → ∀ s r : Horizon T, W j (brownianTime s) ⟂ᵢ[P] W k (brownianTime r)) :
    ⟪noiseIntegralSum hW hT f,noiseIntegralSum hW hT g⟫_ℝ =
      ∑ j, ⟪f j,g j⟫_ℝ := by
  classical
  simp only [noiseIntegralSum,sum_inner,inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ (k : J) : ⟪wienerIntegral (hW j) hT (f j), wienerIntegral (hW k) hT (g k)⟫_ℝ =
      if k = j then ⟪f j,g j⟫_ℝ else 0 := by
    split_ifs with h
    · subst k
      exact (wienerIntegral (hW j) hT).inner_map_map _ _
    · exact wienerIntegral_independent_noises (hW j) hT (hW k)
        (hI j k (Ne.symm h)) _ _
  simp only [h₁,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem noiseIntegralSum_indep (f : J → Lp ℝ 2 (timeMeasure T))
    (g : J' → Lp ℝ 2 (timeMeasure T))
    (hI : ∀ j k (s r : Horizon T), W j (brownianTime s) ⟂ᵢ[P] N k (brownianTime r)) :
    ⟪noiseIntegralSum hW hT f,noiseIntegralSum hN hT g⟫_ℝ = 0 := by
  simp only [noiseIntegralSum,sum_inner,inner_sum]
  exact Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun j _ =>
    wienerIntegral_independent_noises (hW j) hT (hN k) (hI j k) _ _))

omit [IsProbabilityMeasure P] in
theorem noiseIntegralSum_initial_orthogonal (x : Lp ℝ 2 P)
    (hx : ∀ j (s : Horizon T), ⟪x, brownianLp (hW j) (brownianTime s)⟫_ℝ = 0)
    (g : J → Lp ℝ 2 (timeMeasure T)) :
    ⟪x,noiseIntegralSum hW hT g⟫_ℝ = 0 := by
  simp only [noiseIntegralSum,inner_sum]
  exact Finset.sum_eq_zero (fun j _ => wienerIntegral_orthogonal_of_pulses (hW j) hT x
    (hx j) (g j))

theorem noiseIntegralSum_centered (f : J → Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, noiseIntegralSum hW hT f ω ∂P = 0 := by
  unfold noiseIntegralSum
  rw [integral_congr_ae (Lp.coeFn_finsetSum Finset.univ (fun j => wienerIntegral (hW j) hT (f j)))]
  simp_rw [Finset.sum_apply]
  rw [MeasureTheory.integral_finsetSum]
  · simp [wienerIntegral_centered]
  · intro j _
    exact (Lp.memLp (wienerIntegral (hW j) hT (f j))).integrable (by norm_num)

end LowRankFiltering
