import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-! Differentiating an integral solution represented by a Volterra resolvent. -/

namespace Isoholonomic.VolterraDerivative

open ContinuousLinearMap

variable {E R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

/-- The strict derivative of the resolvent \(u\mapsto(1-Vu)^{-1}\).
For the control equation, \(V u\) is its bounded Volterra operator. -/
theorem hasStrictFDerivAt_resolvent (V : E →L[ℝ] R) (u : E) (U : Rˣ)
    (hU : (U : R) = 1 - V u) :
    HasStrictFDerivAt (fun w => Ring.inverse (1 - V w))
      ((mulLeftRight ℝ R (↑U⁻¹) (↑U⁻¹)).comp V) u := by
  have hlinear : HasStrictFDerivAt (fun w => 1 - V w) (-V) u := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using (V.hasStrictFDerivAt (x := u)).neg.const_add
      (1 : R)
  have hinv : HasStrictFDerivAt Ring.inverse
      (-mulLeftRight ℝ R (↑U⁻¹) (↑U⁻¹)) (1 - V u) := by
    simpa only [← hU] using hasStrictFDerivAt_ringInverse (𝕜 := ℝ) U
  have hcomp := hinv.comp u hlinear
  have hderiv :
      (-mulLeftRight ℝ R (↑U⁻¹) (↑U⁻¹)).comp (-V) =
        (mulLeftRight ℝ R (↑U⁻¹) (↑U⁻¹)).comp V := by
    ext w
    simp
  rw [hderiv] at hcomp
  exact hcomp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Applying the resolvent to initial data gives a strict derivative of the
solution in the path space. -/
theorem hasStrictFDerivAt_solution (V : E →L[ℝ] (X →L[ℝ] X))
    (u : E) (x₀ : X) (U : (X →L[ℝ] X)ˣ) (hU : (U : X →L[ℝ] X) = 1 - V u) :
    HasStrictFDerivAt (fun w => Ring.inverse (1 - V w) x₀)
      ((ContinuousLinearMap.apply ℝ X x₀).comp
        ((mulLeftRight ℝ (X →L[ℝ] X) (↑U⁻¹) (↑U⁻¹)).comp V)) u :=
  (ContinuousLinearMap.apply ℝ X x₀).hasStrictFDerivAt.comp u
    (hasStrictFDerivAt_resolvent V u U hU)

end Isoholonomic.VolterraDerivative

#print axioms Isoholonomic.VolterraDerivative.hasStrictFDerivAt_resolvent
#print axioms Isoholonomic.VolterraDerivative.hasStrictFDerivAt_solution
