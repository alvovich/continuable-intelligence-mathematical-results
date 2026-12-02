import LowRankFiltering.LiteralStochasticModel
import Mathlib.Analysis.Real.Sqrt

/-! # Deterministic noise kernels with exact time-window support -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral
open scoped InnerProductSpace ProbabilityTheory ENNReal NNReal Topology

noncomputable def windowKernel {T : ℝ} (hT : 0 ≤ T)
    (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) : Lp ℝ 2 (timeMeasure T) :=
  ((Lp.memLp (boundedTimeKernel hT f hf)).indicator (s := Ioc a b) measurableSet_Ioc).toLp
    ((Ioc a b).indicator (boundedTimeKernel hT f hf))

theorem boundedTimeKernel_coeFn {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Continuous f) :
    (boundedTimeKernel hT f hf : ℝ → ℝ) =ᵐ[timeMeasure T] f :=
  MemLp.coeFn_toLp _

theorem windowKernel_coeFn {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    (windowKernel hT f hf a b : ℝ → ℝ) =ᵐ[timeMeasure T] (Ioc a b).indicator f := by
  apply (MemLp.coeFn_toLp _).trans
  filter_upwards [boundedTimeKernel_coeFn hT f hf] with s hs
  by_cases h : s ∈ Ioc a b <;> simp [h,hs]

theorem windowKernel_add_adjacent {T a b c : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    windowKernel hT f hf a b + windowKernel hT f hf b c = windowKernel hT f hf a c := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (windowKernel hT f hf a b) (windowKernel hT f hf b c),
    windowKernel_coeFn hT f hf a b, windowKernel_coeFn hT f hf b c,
    windowKernel_coeFn hT f hf a c] with s hs h₁ h₂ h₃
  rw [hs,Pi.add_apply,h₁,h₂,h₃]
  by_cases hl : s ≤ b
  · by_cases h : a < s
    · simp [Set.indicator,mem_Ioc,h,hl,hl.trans hbc,not_lt.mpr hl]
    · simp [Set.indicator,mem_Ioc,h,not_lt.mpr hl]
  · have hl' : b < s := lt_of_not_ge hl
    by_cases h : s ≤ c
    · simp [Set.indicator,mem_Ioc,hl,hl',h,hab.trans_lt hl']
    · simp [Set.indicator,mem_Ioc,hl,h]

theorem windowKernel_norm_sq {T a b : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (f : ℝ → ℝ) (hf : Continuous f) :
    ‖windowKernel hT f hf a b‖^2 = ∫ s in a..b, (f s)^2 := by
  let g := windowKernel hT f hf a b
  change ‖g‖^2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab]
  have he : (fun s => ⟪g s,g s⟫_ℝ) =ᵐ[timeMeasure T] (Ioc a b).indicator (fun s => f s^2) := by
    filter_upwards [windowKernel_coeFn hT f hf a b] with s hs
    rw [hs]
    by_cases h : s ∈ Ioc a b <;> simp [h,pow_two]
  rw [integral_congr_ae he, MeasureTheory.integral_indicator measurableSet_Ioc]
  change (∫ s in Ioc a b, f s ^ 2 ∂volume.restrict (Icc 0 T)) = _
  have hsub : Ioc a b ⊆ Icc 0 T := fun s hs => ⟨ha.trans hs.1.le,hs.2.trans hb⟩
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub]

theorem windowKernel_bound {T a b C : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : Continuous f) (hbnd : ∀ s ∈ Ioc a b, |f s| ≤ C) :
    ‖windowKernel hT f hf a b‖ ≤ C * Real.sqrt (b-a) := by
  have hI : (∫ s in a..b, f s^2) ≤ C^2 * (b-a) := by
    calc
      _ ≤ ∫ _ in a..b, C^2 := by
        apply intervalIntegral.integral_mono_ae_restrict hab
        · exact (hf.pow 2).intervalIntegrable a b
        · exact intervalIntegrable_const
        · rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have he := hbnd s hs
          nlinarith [sq_abs (f s),mul_nonneg (sub_nonneg.mpr he) (add_nonneg hC (abs_nonneg (f s)))]
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have hs : (C * Real.sqrt (b-a))^2 = C^2 * (b-a) := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
  have hK := windowKernel_norm_sq hT ha hab hb f hf
  have hR : 0 ≤ C * Real.sqrt (b-a) := by positivity
  nlinarith [norm_nonneg (windowKernel hT f hf a b)]

theorem windowKernel_coe_add {T : ℝ} (hT : 0 ≤ T) (a b : ℝ)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    windowKernel hT (fun s => f s + g s) (hf.add hg) a b =
      windowKernel hT f hf a b + windowKernel hT g hg a b := by
  apply Lp.ext
  filter_upwards [windowKernel_coeFn hT (fun s => f s + g s) (hf.add hg) a b,
    Lp.coeFn_add (windowKernel hT f hf a b) (windowKernel hT g hg a b),
    windowKernel_coeFn hT f hf a b,windowKernel_coeFn hT g hg a b] with s h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,h₃,h₄]
  by_cases h : s ∈ Ioc a b <;> simp [h]

theorem windowKernel_coe_smul {T : ℝ} (hT : 0 ≤ T) (a b c : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    windowKernel hT (fun s => c * f s) (continuous_const.mul hf) a b =
      c • windowKernel hT f hf a b := by
  apply Lp.ext
  filter_upwards [windowKernel_coeFn hT (fun s => c * f s) (continuous_const.mul hf) a b,
    Lp.coeFn_smul c (windowKernel hT f hf a b),
    windowKernel_coeFn hT f hf a b] with s h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,smul_eq_mul]
  by_cases h : s ∈ Ioc a b <;> simp [h]

theorem windowKernel_finset_sum {ι : Type*} [Countable ι] {T : ℝ} (hT : 0 ≤ T) (a b : ℝ)
    (I : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (H : Continuous (fun s => ∑ i ∈ I, f i s)) :
    windowKernel hT (fun s => ∑ i ∈ I, f i s) H a b =
      ∑ i ∈ I, windowKernel hT (f i) (hf i) a b := by
  apply Lp.ext
  filter_upwards [windowKernel_coeFn hT _ H a b,
    Lp.coeFn_finsetSum I (fun i => windowKernel hT (f i) (hf i) a b),
    ae_all_iff.mpr (fun i => windowKernel_coeFn hT (f i) (hf i) a b)] with s h₁ h₂ h₃
  rw [h₁,h₂,Finset.sum_apply]
  by_cases h : s ∈ Ioc a b
  · simp only [Set.indicator_of_mem h]
    exact Finset.sum_congr rfl (fun i _ => by rw [h₃ i,Set.indicator_of_mem h])
  · simp [Set.indicator_of_notMem h,h₃]

theorem continuousOn_windowKernel {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Continuous f) :
    ContinuousOn (fun t => windowKernel hT f hf 0 t) (Icc 0 T) := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,le_rfl,hT⟩ hf.abs.continuousOn
  let C := |f r|
  have hC : 0 ≤ C := abs_nonneg _
  have hmod (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      dist (windowKernel hT f hf 0 s) (windowKernel hT f hf 0 t) ≤
        C * Real.sqrt (dist s t) := by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm s t,dist_comm (windowKernel hT f hf 0 s)]
      exact this t s ht hs (le_of_not_ge hst)
    have hsplit := windowKernel_add_adjacent hT hs.1 hst f hf
    rw [dist_comm,dist_eq_norm,← hsplit,add_sub_cancel_left,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact windowKernel_bound hT hs.1 hst ht.2 hC f hf
      (fun u hu => hm ⟨hs.1.trans hu.1.le,hu.2.trans ht.2⟩)
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Tendsto (fun s : ℝ => C * Real.sqrt (dist s t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => C * Real.sqrt (dist s t)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Icc 0 T) (x := t)
  have hmemb : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Icc (0 : ℝ) T := self_mem_nhdsWithin
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hmemb.mono (fun s hs => hmod s t hs ht)) hh

theorem windowKernel_const_clock {T : ℝ} (hT : 0 ≤ T) (s : Horizon T) :
    windowKernel hT (fun _ => 1) continuous_const 0 s.val = clockPulse s := by
  apply Lp.ext
  have hclock : (clockPulse s : ℝ → ℝ) =ᵐ[timeMeasure T] (Icc 0 s.val).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  filter_upwards [windowKernel_coeFn hT (fun _ => 1) continuous_const 0 s.val,hclock,
    Ioc_ae_eq_Icc (μ := timeMeasure T) (a := 0) (b := s.val)] with x hx hy hz
  rw [hx,hy]
  by_cases h : x ∈ Ioc 0 s.val
  · have h' : x ∈ Icc 0 s.val := hz.mp h
    simp [h,h']
  · have h' : x ∉ Icc 0 s.val := fun he => h (hz.mpr he)
    simp [h,h']

theorem wienerIntegral_window_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {T a b C : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : Continuous f) (hfC : ∀ s ∈ Ioc a b, |f s| ≤ C) :
    ‖wienerIntegral hB hT (windowKernel hT f hf a b)‖ ≤ C * Real.sqrt (b-a) := by
  rw [LinearIsometry.norm_map]
  exact windowKernel_bound hT ha hab hb hC f hf hfC

end LowRankFiltering
