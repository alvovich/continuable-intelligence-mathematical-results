import Mathlib

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace IsoholonomicWeakIntegral

variable {E : Type*} [NormedAddCommGroup E]

section Hilbert

variable [InnerProductSpace ℝ E]

/-- A bounded weakly convergent sequence can be paired with strongly convergent tests. -/
theorem tendsto_inner_weak_strong {u v : ℕ → E} {x y : E} (R : ℝ)
    (hR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ z : E, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ))
    (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => ⟪u n, v n⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) := by
  have hz : Tendsto (fun n => v n - y) atTop (𝓝 (0 : E)) := by
    simpa using hv.sub (show Tendsto (fun _ : ℕ => y) atTop (𝓝 y) from tendsto_const_nhds)
  have hbound : Tendsto (fun n => R * ‖v n - y‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (show Tendsto (fun _ : ℕ => R) atTop (𝓝 R) from tendsto_const_nhds).mul hz.norm
  have herr : Tendsto (fun n => ⟪u n, v n - y⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _))) hbound
  simpa [inner_sub_right] using (hu y).add herr

end Hilbert

variable {K : Type*} [MeasurableSpace K] {μ : Measure K}

/-- Restriction to a fixed measurable set, as multiplication by its indicator in `L²`. -/
noncomputable def maskL2 (s : Set K) (hs : MeasurableSet s) (f : Lp E 2 μ) : Lp E 2 μ :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

theorem maskL2_ae (s : Set K) (hs : MeasurableSet s) (f : Lp E 2 μ) :
    maskL2 s hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

theorem maskL2_sub (s : Set K) (hs : MeasurableSet s) (f g : Lp E 2 μ) :
    maskL2 s hs (f - g) = maskL2 s hs f - maskL2 s hs g := by
  apply Lp.ext
  filter_upwards [maskL2_ae s hs (f - g), maskL2_ae s hs f, maskL2_ae s hs g,
    Lp.coeFn_sub f g, Lp.coeFn_sub (maskL2 s hs f) (maskL2 s hs g)] with t hfg hf hg hsub hmask
  change (f - g) t = f t - g t at hsub
  change (maskL2 s hs f - maskL2 s hs g) t = maskL2 s hs f t - maskL2 s hs g t at hmask
  rw [hfg, hmask]
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, hsub, hf, hg, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, hf, hg, Set.indicator_of_notMem ht, Set.indicator_of_notMem
    ht, sub_zero]

theorem norm_maskL2_le (s : Set K) (hs : MeasurableSet s) (f : Lp E 2 μ) :
    ‖maskL2 s hs f‖ ≤ ‖f‖ := by
  rw [maskL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_indicator_le f)

theorem continuous_maskL2 (s : Set K) (hs : MeasurableSet s) :
    Continuous (maskL2 (E := E) (μ := μ) s hs) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, ← maskL2_sub] using
    norm_maskL2_le s hs (f - g)

variable [InnerProductSpace ℝ E]

theorem integral_inner_maskL2 (s : Set K) (hs : MeasurableSet s) (f g : Lp E 2 μ) :
    ⟪f, maskL2 s hs g⟫_ℝ = ∫ t in s, ⟪f t, g t⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [maskL2_ae s hs g] with t h
  by_cases ht : t ∈ s <;> simp [h, ht]


section ContinuousKernels

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
variable [TopologicalSpace K] [BorelSpace K] [CompactSpace K]
variable [SecondCountableTopology K] [IsFiniteMeasure μ]

/-- If a compact-domain coefficient converges uniformly and bounded controls converge weakly
in `L²`, the scalar bilinear integrals converge on every fixed measurable subset. -/
theorem tendsto_setIntegral_bilinear_of_weak
    (B : F →L[ℝ] E →L[ℝ] ℝ) (s : Set K) (hs : MeasurableSet s)
    (Q : ℕ → C(K, F)) (q : C(K, F)) (hQ : Tendsto Q atTop (𝓝 q))
    (u : ℕ → Lp E 2 μ) (x : Lp E 2 μ) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ z : Lp E 2 μ, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ)) :
    Tendsto (fun n => ∫ t in s, B (Q n t) (u n t) ∂μ) atTop
      (𝓝 (∫ t in s, B (q t) (x t) ∂μ)) := by
  let kernel : C(F, E) :=
    ⟨fun f => (InnerProductSpace.toDual ℝ E).symm (B f),
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp B.continuous⟩
  let test (f : C(K, F)) : Lp E 2 μ :=
    maskL2 s hs (ContinuousMap.toLp 2 μ ℝ (kernel.comp f))
  have htest : Continuous test :=
    (continuous_maskL2 s hs).comp
      ((ContinuousMap.toLp 2 μ ℝ).continuous.comp kernel.continuous_postcomp)
  have hpair (f : C(K, F)) (v : Lp E 2 μ) :
      ⟪v, test f⟫_ℝ = ∫ t in s, B (f t) (v t) ∂μ := by
    dsimp only [test]
    rw [integral_inner_maskL2]
    apply integral_congr_ae
    filter_upwards [(ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (kernel.comp f)).filter_mono
      (ae_mono Measure.restrict_le_self)] with t ht
    rw [ht, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h := tendsto_inner_weak_strong R hR hu ((htest.tendsto q).comp hQ)
  simpa only [Function.comp_apply, hpair] using h


/-- A bounded bilinear integrand with finite-dimensional output preserves the endpoint
limit of uniformly convergent coefficients and bounded weakly convergent controls. -/
theorem tendsto_setIntegral_bilinear_finiteDimensional_of_weak
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (B : F →L[ℝ] E →L[ℝ] Y) (s : Set K) (hs : MeasurableSet s)
    (Q : ℕ → C(K, F)) (q : C(K, F)) (hQ : Tendsto Q atTop (𝓝 q))
    (u : ℕ → Lp E 2 μ) (x : Lp E 2 μ) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ z : Lp E 2 μ, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ)) :
    Tendsto (fun n => ∫ t in s, B (Q n t) (u n t) ∂μ) atTop
      (𝓝 (∫ t in s, B (q t) (x t) ∂μ)) := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let e := (Module.finBasis ℝ Y).equivFunL
  have hb (f : C(K, F)) (v : Lp E 2 μ) :
      Integrable (fun t => B (f t) (v t)) μ :=
    B.integrable_of_bilin_of_bdd_left ‖f‖ f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm) ((Lp.memLp v).integrable (by norm_num))
  have hcoord (i : Fin (Module.finrank ℝ Y)) :
      Tendsto (fun n => e (∫ t in s, B (Q n t) (u n t) ∂μ) i) atTop
        (𝓝 (e (∫ t in s, B (q t) (x t) ∂μ) i)) := by
    let L : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    let B' : F →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E Y ℝ L).comp B
    have hcomm (f : C(K, F)) (v : Lp E 2 μ) :
        (∫ t in s, B' (f t) (v t) ∂μ) = e (∫ t in s, B (f t) (v t) ∂μ) i :=
      L.integral_comp_comm (hb f v).restrict
    simpa only [hcomm] using tendsto_setIntegral_bilinear_of_weak B' s hs Q q hQ u x R hR hu
  have h := tendsto_pi_nhds.mpr hcoord
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto _).comp h


/-- Integral equations with finite-dimensional trajectories pass to the weak-control,
uniform-trajectory limit. The integration set may depend on the endpoint. -/
theorem integralEquation_of_weakLimit
    [FiniteDimensional ℝ F]
    (B : F →L[ℝ] E →L[ℝ] F) (s : K → Set K) (hs : ∀ t, MeasurableSet (s t)) (t₀ : K)
    (Q : ℕ → C(K, F)) (q : C(K, F)) (hQ : Tendsto Q atTop (𝓝 q))
    (u : ℕ → Lp E 2 μ) (x : Lp E 2 μ) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ z : Lp E 2 μ, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ))
    (hEq : ∀ n t, Q n t = Q n t₀ + ∫ z in s t, B (Q n z) (u n z) ∂μ) :
    ∀ t, q t = q t₀ + ∫ z in s t, B (q z) (x z) ∂μ := by
  intro t
  have hvalue (v : K) : Tendsto (fun n => Q n v) atTop (𝓝 (q v)) :=
    ((continuous_eval_const v).tendsto q).comp hQ
  have hIntegral := tendsto_setIntegral_bilinear_finiteDimensional_of_weak
    B (s t) (hs t) Q q hQ u x R hR hu
  have hright := (hvalue t₀).add hIntegral
  have hseq : (fun n => Q n t₀ + ∫ z in s t, B (Q n z) (u n z) ∂μ) =
      fun n => Q n t := funext fun n => (hEq n t).symm
  rw [hseq] at hright
  exact tendsto_nhds_unique (hvalue t) hright

end ContinuousKernels

end IsoholonomicWeakIntegral

#print axioms IsoholonomicWeakIntegral.tendsto_inner_weak_strong
#print axioms IsoholonomicWeakIntegral.integral_inner_maskL2
#print axioms IsoholonomicWeakIntegral.tendsto_setIntegral_bilinear_of_weak
#print axioms IsoholonomicWeakIntegral.tendsto_setIntegral_bilinear_finiteDimensional_of_weak
#print axioms IsoholonomicWeakIntegral.integralEquation_of_weakLimit
