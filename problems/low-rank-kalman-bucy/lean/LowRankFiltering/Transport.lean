import LowRankFiltering.FundamentalSolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive


/-! # Inhomogeneous Lyapunov transport along the implemented drift -/

namespace LowRankFiltering

open MeasureTheory Set intervalIntegral

noncomputable section

/-- Fundamental theorem of calculus for an absolutely continuous vector-valued function with an
integrable almost-everywhere derivative. -/
theorem sub_eq_integral_of_absolutelyContinuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f f' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hf' : IntervalIntegrable f' volume a b)
    (hd : ∀ᵐ x, x ∈ Icc a b → HasDerivAt f (f' x) x) :
    f b - f a = ∫ x in a..b, f' x := by
  have hg : AbsolutelyContinuousOnInterval (fun x => f x - ∫ v in a..x, f' v) a b :=
    hf.sub (absolutelyContinuousOnInterval_integral hf' left_mem_uIcc)
  have hd0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (fun x => f x - ∫ v in a..x, f' v) 0 x := by
    filter_upwards [hd, hf'.ae_hasDerivAt_integral] with x h1 h2 hx
    rw [uIcc_of_le hab] at hx
    have := (h1 hx).sub (h2 (by rw [uIcc_of_le hab]; exact hx) a left_mem_uIcc)
    rwa [sub_self] at this
  obtain ⟨c, hc⟩ := hg.const_of_ae_hasDerivAt_zero hd0
  have ha := hc a left_mem_uIcc
  have hb := hc b right_mem_uIcc
  simp only [integral_same, sub_zero] at ha
  rw [← ha] at hb
  rw [← hb]
  abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `star` preserves absolute continuity (it is an isometry). -/
theorem absCont_star {f : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => star (f t)) a b := by
  refine absolutelyContinuousOnInterval_of_dist_le (C := 1) (D := 0) hf hf fun x _ y _ => ?_
  rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star, one_mul, zero_mul, add_zero]

/-- Transport an inhomogeneous Lyapunov equation using the existing fundamental solution.
The input is a deterministic operator equation with an integrable forcing term. -/
theorem lyapunov_variation_of_constants {a b s t : ℝ} {F V H : ℝ → E →L[ℝ] E}
    (sol : FundamentalSolution (fun r => -F r) a b) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hV : AbsolutelyContinuousOnInterval V a b) (hH : IntervalIntegrable H volume a b)
    (hode : ∀ᵐ r, r ∈ Icc a b →
      HasDerivAt V (F r * V r + V r * star (F r) + H r) r) :
    V t = sol.propagator t s * V s * star (sol.propagator t s) +
      ∫ r in s..t, sol.propagator t r * H r * star (sol.propagator t r) := by
  let W (r : ℝ) := sol.propagator t r
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le (has.trans (hst.trans htb))]
    exact Icc_subset_Icc has htb
  have hW : AbsolutelyContinuousOnInterval W a b := by
    simpa [W, FundamentalSolution.propagator] using
      LowRankFiltering.AbsolutelyContinuousOnInterval.clm_comp
        sol.inv_absCont (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (sol.sol t))
  have hWs : AbsolutelyContinuousOnInterval (fun r => star (W r)) a b :=
    absCont_star hW
  have hprod : AbsolutelyContinuousOnInterval (fun r => W r * V r * star (W r)) s t :=
    (LowRankFiltering.AbsolutelyContinuousOnInterval.mul_ring
       (LowRankFiltering.AbsolutelyContinuousOnInterval.mul_ring hW hV) hWs).mono hsub
  have hint : IntervalIntegrable (fun r => W r * H r * star (W r)) volume s t := by
    have hleft := (hH.mono_set hsub).continuousOn_mul (hW.mono hsub).continuousOn
    exact hleft.mul_continuousOn (hWs.mono hsub).continuousOn
  have hd : ∀ᵐ r, r ∈ Icc s t →
      HasDerivAt (fun x => W x * V x * star (W x)) (W r * H r * star (W r)) r := by
    filter_upwards [sol.propagator_hasDerivAt_right t, hode] with r hW' hV' hr
    have hr' : r ∈ Icc a b := ⟨has.trans hr.1, hr.2.trans htb⟩
    have hW' : HasDerivAt W (-(W r * F r)) r := by
      simpa only [W, mul_neg] using hW' hr'
    refine (((hW'.mul (hV' hr')).mul hW'.star).congr_deriv ?_)
    simp only [Pi.mul_apply, star_neg, star_mul]
    noncomm_ring
  have eq := sub_eq_integral_of_absolutelyContinuous hst hprod hint hd
  have hWtt : W t = 1 := sol.propagator_self ⟨has.trans hst, htb⟩
  rw [hWtt, star_one, one_mul, mul_one] at eq
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

end

end LowRankFiltering
