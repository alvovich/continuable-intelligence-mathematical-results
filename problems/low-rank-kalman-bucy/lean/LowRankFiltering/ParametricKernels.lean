import LowRankFiltering.TimeKernelWindows
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Continuity of a moving-window deterministic Wiener integrand -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral Matrix
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

theorem windowKernel_sub {T : ℝ} (hT : 0 ≤ T) (a b : ℝ)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    windowKernel hT f hf a b - windowKernel hT g hg a b =
      windowKernel hT (fun r => f r - g r) (hf.sub hg) a b := by
  apply Lp.ext
  filter_upwards [windowKernel_coeFn hT f hf a b,windowKernel_coeFn hT g hg a b,
    windowKernel_coeFn hT (fun r => f r-g r) (hf.sub hg) a b,
    Lp.coeFn_sub (windowKernel hT f hf a b) (windowKernel hT g hg a b)] with r h₁ h₂ h₃ h₄
  rw [h₄,Pi.sub_apply,h₁,h₂,h₃]
  by_cases hr : r ∈ Ioc a b <;> simp [hr]

theorem continuous_section (g : ℝ × ℝ → ℝ) (hg : Continuous g) (s : ℝ) :
    Continuous (fun r => g (s,r)) :=
  hg.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1400000 in
-- The modulus bound controls both the continuous integrand and the moving support.
theorem continuousOn_parametricWindow {T : ℝ} (hT : 0 ≤ T)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    ContinuousOn (fun s => windowKernel hT (fun r => g (s,r))
      (continuous_section g hg s) 0 s) (Icc 0 T) := by
  let U (s a : ℝ) := windowKernel hT (fun r => g (s,r)) (continuous_section g hg s) 0 a
  let S := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T
  have hu : UniformContinuousOn g S :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg.continuousOn
  intro t ht
  change ContinuousWithinAt (fun s => U s s) (Icc 0 T) t
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  let C := ε / 2 / (Real.sqrt T + 1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu C hC
  have hmod : ContinuousWithinAt (U t) (Icc 0 T) t :=
    continuousOn_windowKernel hT _ (continuous_section g hg t) t ht
  obtain ⟨η,hη,hcut⟩ := Metric.continuousWithinAt_iff.mp hmod (ε/2) hhalf
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro s hs hst
  have hδ' := hst.trans_le (min_le_left δ η)
  have hη' := hst.trans_le (min_le_right δ η)
  have hK : ‖U s s-U t s‖ ≤ C * Real.sqrt s := by
    unfold U
    rw [windowKernel_sub]
    have hbnd (r : ℝ) (hr : r ∈ Ioc 0 s) : |g (s,r) - g (t,r)| ≤ C := by
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans hs.2⟩
      have hpair : dist (s,r) (t,r) < δ := by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
        exact hδ'
      exact (hclose (s,r) ⟨hs,hr'⟩ (t,r) ⟨ht,hr'⟩ hpair).le
    have hb := windowKernel_bound hT le_rfl hs.1 hs.2 hC.le (fun r => g (s,r) - g (t,r))
      ((continuous_section g hg s).sub (continuous_section g hg t)) hbnd
    simpa only [sub_zero] using hb
  have hKT : C * Real.sqrt s < ε/2 := by
    calc
      _ ≤ C * Real.sqrt T :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) hC.le
      _ < _ := by
        have he : C * (Real.sqrt T + 1) = ε/2 := by
          unfold C
          exact div_mul_cancel₀ _ (by positivity)
        nlinarith [hC]
  have hs' : dist (U t s) (U t t) < ε/2 := hcut hs hη'
  calc
    dist (U s s) (U t t) ≤ dist (U s s) (U t s) + dist (U t s) (U t t) := dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add ((dist_eq_norm _ _).trans_le hK |>.trans_lt hKT) hs'
    _ = ε := by ring

end LowRankFiltering
