import LowRankFiltering.FundamentalSolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A normalized differentiable fundamental frame for a continuous coefficient -/

namespace LowRankFiltering

open LowRankFiltering MeasureTheory Set Filter intervalIntegral
open scoped Topology

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Forward and inverse frames of the original coefficient on the interval including endpoints. -/
structure ContinuousFrame (F : ℝ → E) (T : ℝ) where
  forward : ℝ → E
  backward : ℝ → E
  forwardContinuous : Continuous forward
  backwardContinuous : Continuous backward
  forwardZero : forward 0 = 1
  inverse : ∀ t ∈ Icc 0 T, forward t * backward t = 1
  inverse' : ∀ t ∈ Icc 0 T, backward t * forward t = 1
  derivative : ∀ t ∈ Icc 0 T, HasDerivAt forward (F t * forward t) t
  derivative' : ∀ t ∈ Icc 0 T, HasDerivAt backward (-(backward t * F t)) t

theorem exists_continuousFrame [CompleteSpace E] [FiniteDimensional ℝ E]
    (F : ℝ → E) (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) :
    Nonempty (ContinuousFrame F T) := by
  let a : ℝ := -1
  let b := T + 1
  have hab : a ≤ b := by dsimp [a,b]; linarith
  obtain ⟨S⟩ := exists_fundamentalSolution (A := fun s => -F s) hab
    (hF.neg.intervalIntegrable (μ := volume) _ _)
  let clip (t : ℝ) := max a (min b t)
  have hc : Continuous clip := by unfold clip; fun_prop
  have hclip (t : ℝ) : clip t ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hclip_id (t : ℝ) (ht : t ∈ Icc a b) : clip t = t := by
    dsimp [clip]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let A (t : ℝ) := S.sol (clip t)
  let B (t : ℝ) := S.inv (clip t)
  have hAc : Continuous A := by
    have h := S.sol_absCont.continuousOn
    rw [uIcc_of_le hab] at h
    exact h.comp_continuous hc hclip
  have hBc : Continuous B := by
    have h := S.inv_absCont.continuousOn
    rw [uIcc_of_le hab] at h
    exact h.comp_continuous hc hclip
  have hAB (t : ℝ) : A t * B t = 1 := S.sol_mul_inv _ (hclip t)
  have hBA (t : ℝ) : B t * A t = 1 := S.inv_mul_sol _ (hclip t)
  let U (t : ℝ) := A t * B 0
  let L (t : ℝ) := A 0 * B t
  have hu : Continuous U := hAc.mul continuous_const
  have hl : Continuous L := continuous_const.mul hBc
  have hInv (t : ℝ) : U t * L t = 1 := by
    change (A t * B 0) * (A 0 * B t) = 1
    calc
      _ = A t * (B 0 * A 0) * B t := by noncomm_ring
      _ = 1 := by rw [hBA,mul_one,hAB]
  have hIcc (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Ioo a b :=
    ⟨by dsimp [a]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩
  have hEq (x : ℝ) (hx : x ∈ Icc a b) :
      A x = 1 + ∫ r in a..x, F r * A r := by
    have hG := S.sol_eq x hx
    have hI : (∫ r in a..x, F r * A r) = ∫ r in a..x, F r * S.sol r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc a b := by
        rw [uIcc_of_le hx.1] at hr
        exact ⟨hr.1,hr.2.trans hx.2⟩
      change F r * S.sol (clip r) = _
      rw [hclip_id _ hr']
    change S.sol (clip x) = _
    rw [hclip_id _ hx,hI,hG]
    simp only [neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add]
  have hEq' (x : ℝ) (hx : x ∈ Icc a b) :
      B x = 1 + ∫ r in a..x, -(B r * F r) := by
    have hG := S.inv_eq x hx
    have hI : (∫ r in a..x, -(B r * F r)) = ∫ r in a..x, S.inv r * -F r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc a b := by
        rw [uIcc_of_le hx.1] at hr
        exact ⟨hr.1,hr.2.trans hx.2⟩
      change -(S.inv (clip r) * F r) = S.inv r * -F r
      rw [hclip_id _ hr',mul_neg]
    change S.inv (clip x) = _
    rw [hclip_id _ hx,hI,hG]
  refine ⟨⟨U,L,hu,hl,hAB 0,fun t _ => hInv t,
    fun t _ => mul_eq_one_comm_of_finiteDimensional (hInv t),?_,?_⟩⟩
  · intro t ht
    have hI : Continuous (fun r => F r * A r) := hF.mul hAc
    have hD := intervalIntegral.integral_hasDerivAt_right
      (hI.intervalIntegrable (μ := volume) a t) hI.stronglyMeasurable.stronglyMeasurableAtFilter
      hI.continuousAt
    have hA' : HasDerivAt A (F t * A t) t := by
      apply (hD.const_add (1 : E)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (hIcc t ht).1 (hIcc t ht).2] with x hx
      exact hEq x ⟨hx.1.le,hx.2.le⟩
    exact (hA'.mul_const (B 0)).congr_deriv (mul_assoc _ _ _)
  · intro t ht
    have hI : Continuous (fun r => -(B r * F r)) := (hBc.mul hF).neg
    have hD := intervalIntegral.integral_hasDerivAt_right
      (hI.intervalIntegrable (μ := volume) a t) hI.stronglyMeasurable.stronglyMeasurableAtFilter
      hI.continuousAt
    have hB' : HasDerivAt B (-(B t * F t)) t := by
      apply (hD.const_add (1 : E)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (hIcc t ht).1 (hIcc t ht).2] with x hx
      exact hEq' x ⟨hx.1.le,hx.2.le⟩
    apply (hB'.const_mul (A 0)).congr_deriv
    rw [mul_neg, ← mul_assoc]

end LowRankFiltering
