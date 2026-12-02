import Isoholonomic.Frames.ExactMinimum.ControlPath
import Isoholonomic.Frames.ExactMinimum.NormalControl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous representatives for normal control equations

An absolutely continuous path whose almost-everywhere derivative is continuous on the
unit interval has the corresponding derivative within the interval, including at its
endpoints.
-/

noncomputable section

namespace Isoholonomic.NormalRegularity

open MeasureTheory Set Filter
open scoped Interval

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Promote an almost-everywhere derivative with a continuous representative to a
derivative within the entire unit interval. -/
theorem hasDerivWithinAt_of_ac_ae_continuousOn {Q f : ℝ → E}
    (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt Q (f t) t)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt Q (f t) (Icc 0 1) t := by
  let I := Icc (0 : ℝ) 1
  let cut : ℝ → E := I.indicator f
  have hcut : Integrable cut :=
    (hf.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  let clamp : ℝ → E := fun s => f (Set.projIcc 0 1 zero_le_one s)
  have hclamp : Continuous clamp := hf.domRestrict.comp continuous_projIcc
  have hvalue (s : ℝ) (hs : s ∈ I) : clamp s = f s := by
    simp only [clamp, Set.projIcc_of_mem _ hs]
  have hprimitive (s : ℝ) (hs : s ∈ I) :
      Q s = Q 0 + ∫ v in 0..s, clamp v := by
    have hsub : uIcc (0 : ℝ) s ⊆ I := by
      rw [uIcc_of_le hs.1]
      exact fun v hv => ⟨hv.1, hv.2.trans hs.2⟩
    have hQ' : AbsolutelyContinuousOnInterval Q 0 s :=
      hQ.mono (by simpa only [uIcc_of_le zero_le_one] using hsub)
    have hD' : ∀ᵐ v : ℝ, v ∈ uIcc (0 : ℝ) s → HasDerivAt Q (cut v) v := by
      filter_upwards [hD] with v hv hvs
      have hvi := hsub hvs
      rw [show cut v = f v from indicator_of_mem hvi _]
      exact hv hvi
    have hftc := ControlPath.integral_eq_sub_of_ac hQ' hcut hD'
    have hInt : (∫ v in 0..s, clamp v) = ∫ v in 0..s, cut v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [hvalue v (hsub hv), show cut v = f v from indicator_of_mem (hsub hv) _]
    rw [hInt, hftc]
    abel
  have hDclamp := intervalIntegral.integral_hasDerivAt_right
    (hclamp.intervalIntegrable 0 t)
    hclamp.aestronglyMeasurable.stronglyMeasurableAtFilter hclamp.continuousAt
  rw [hvalue t ht] at hDclamp
  exact (hDclamp.const_add (Q 0)).hasDerivWithinAt.congr_of_mem hprimitive ht

end Regularity

section BodyControl

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The body equation with a continuous representative of the control holds at every
point, interpreted within the unit interval. -/
theorem hasDerivWithinAt_of_ae_control {Q u U : ℝ → A}
    (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * u t) t)
    (hu : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → u t = U t)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1)) (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt Q (Q t * U t) (Icc 0 1) t := by
  refine hasDerivWithinAt_of_ac_ae_continuousOn (f := fun s => Q s * U s) hQ ?_ ?_ t ht
  · filter_upwards [hD, hu] with s hs hsu hst
    rw [← hsu hst]
    exact hs (by simpa only [uIcc_of_le zero_le_one] using hst)
  · have hQc : ContinuousOn Q (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using hQ.continuousOn
    exact hQc.mul hU

end BodyControl

section Matrices

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise version of the regularized body equation for the explicit normal formula. -/
theorem matrix_entry_hasDerivWithinAt_of_ae_control {Q u U : ℝ → Matrix ι ι ℂ}
    (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * u t) t)
    (hu : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → u t = U t)
    (hU : ContinuousOn U (Icc (0 : ℝ) 1))
    (t : ℝ) (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivWithinAt (fun s => Q s i j) ((Q t * U t) i j) (Icc 0 1) t :=
  hasDerivWithinAt_pi.mp
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_of_ae_control hQ hD hu hU t ht) i) j

/-- Almost-everywhere normal equations suffice for the explicit exponential trajectory. -/
theorem matrix_normal_eq_of_ac (K : Matrix ι ι ℂ) {Q u U : ℝ → Matrix ι ι ℂ}
    (hQ₀ : Q 0 = 1)
    (hQ : AbsolutelyContinuousOnInterval Q 0 1)
    (hU : AbsolutelyContinuousOnInterval U 0 1)
    (hQ' : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * u t) t)
    (hU' : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt U (K * U t - U t * K) t)
    (hu : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → u t = U t)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    Q t = exp (t • (K + U 0)) * exp (t • -K) := by
  have hUc : ContinuousOn U (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hU.continuousOn
  have hcomm : ContinuousOn (fun s => K * U s - U s * K) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hUc).sub (hUc.mul continuousOn_const)
  refine NormalControl.matrix_trajectory_eq K U Q hQ₀ ?_
    (matrix_entry_hasDerivWithinAt_of_ae_control hQ hQ' hu hUc) ht
  intro s hs i j
  exact hasDerivWithinAt_pi.mp
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_of_ac_ae_continuousOn hU hU' hcomm s hs) i) j

end Matrices

#print axioms hasDerivWithinAt_of_ac_ae_continuousOn
#print axioms hasDerivWithinAt_of_ae_control
#print axioms matrix_entry_hasDerivWithinAt_of_ae_control
#print axioms matrix_normal_eq_of_ac

end Isoholonomic.NormalRegularity
