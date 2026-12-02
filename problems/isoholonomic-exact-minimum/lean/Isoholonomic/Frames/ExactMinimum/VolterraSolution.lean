import Isoholonomic.Frames.ExactMinimum.VolterraOperator
import Isoholonomic.Frames.ExactMinimum.VolterraResolvent
import Isoholonomic.Frames.ExactMinimum.VolterraDerivative

/-!
# Volterra solutions and variations

The resolvent produces the unique path solving the integral equation and a strict
Fréchet derivative in the control variable.
-/

noncomputable section

namespace Isoholonomic.VolterraSolution

open MeasureTheory ContinuousLinearMap VolterraOperator VolterraResolvent
open scoped ENNReal Interval

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- The inverse of `1 - volterra u` on the continuous path space. -/
def resolvent (u : Lp A 1 (volume : Measure ℝ)) : C(Time, A) →L[ℝ] C(Time, A) :=
  ↑((volterraUnit u)⁻¹)

theorem one_sub_mul_resolvent (u : Lp A 1 (volume : Measure ℝ)) :
    (1 - volterra u) * resolvent u = 1 := by
  rw [← coe_volterraUnit, resolvent]
  exact Units.mul_inv (volterraUnit u)

theorem resolvent_mul_one_sub (u : Lp A 1 (volume : Measure ℝ)) :
    resolvent u * (1 - volterra u) = 1 := by
  rw [← coe_volterraUnit, resolvent]
  exact Units.inv_mul (volterraUnit u)

/-- Applying the resolvent solves the inhomogeneous Volterra equation. -/
theorem resolvent_eq_add_volterra (u : Lp A 1 (volume : Measure ℝ)) (F : C(Time, A)) :
    resolvent u F = F + volterra u (resolvent u F) := by
  have h := congrArg (fun L : C(Time, A) →L[ℝ] C(Time, A) => L F) (one_sub_mul_resolvent u)
  change (1 - volterra u) (resolvent u F) = (1 : C(Time, A) →L[ℝ] C(Time, A)) F at h
  simp only [sub_apply, one_apply_eq_self] at h
  exact eq_add_of_sub_eq h

/-- The Volterra equation has a unique continuous solution for each forcing path. -/
theorem eq_resolvent_of_eq_add_volterra (u : Lp A 1 (volume : Measure ℝ))
    (F Q : C(Time, A)) (h : Q = F + volterra u Q) : Q = resolvent u F := by
  have hs : (1 - volterra u) Q = F := by
    simp only [sub_apply, one_apply_eq_self]
    exact sub_eq_of_eq_add h
  calc
    Q = ((resolvent u) * (1 - volterra u)) Q := by
      rw [resolvent_mul_one_sub, one_apply_eq_self]
    _ = resolvent u F := by
      change resolvent u ((1 - volterra u) Q) = _
      rw [hs]

/-- Continuous trajectory from a fixed initial value. -/
def solution (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) : C(Time, A) :=
  resolvent u (ContinuousMap.const Time x₀)

theorem solution_eq_add_volterra (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    solution u x₀ = ContinuousMap.const Time x₀ + volterra u (solution u x₀) :=
  resolvent_eq_add_volterra u _

theorem solution_apply_eq (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) (t : Time) :
    solution u x₀ t =
      x₀ + ∫ s in 0..t.val, VolterraOperator.extend (solution u x₀) s * u s := by
  have h := congrArg (fun Q : C(Time, A) => Q t) (solution_eq_add_volterra u x₀)
  simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, volterra_apply] using h

/-- Strict derivative of the trajectory with respect to the integrable control. -/
def variation (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    Lp A 1 (volume : Measure ℝ) →L[ℝ] C(Time, A) :=
  (resolvent u).comp (volterra.flip (solution u x₀))

theorem variation_apply (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    variation u x₀ h = resolvent u (volterra h (solution u x₀)) :=
  rfl

theorem hasStrictFDerivAt_solution (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    HasStrictFDerivAt (fun w => solution w x₀) (variation u x₀) u := by
  have hfun : (fun w : Lp A 1 (volume : Measure ℝ) => solution w x₀) =
      fun w => (Ring.inverse (1 - volterra w) : C(Time, A) →L[ℝ] C(Time, A))
        (ContinuousMap.const Time x₀) := by
    funext w
    rw [← coe_volterraUnit, Ring.inverse_unit]
    rfl
  rw [hfun]
  have h := VolterraDerivative.hasStrictFDerivAt_solution volterra u
    (ContinuousMap.const Time x₀) (volterraUnit u) (coe_volterraUnit u)
  convert h using 1 <;> rfl

/-- For a direction `h`, the first variation is the unique solution with forcing `V_h Q`. -/
theorem variation_eq_add_volterra (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    variation u x₀ h =
      volterra u (variation u x₀ h) + volterra h (solution u x₀) := by
  rw [variation_apply]
  exact (resolvent_eq_add_volterra u _).trans (add_comm _ _)

theorem variation_apply_eq (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) (t : Time) :
    variation u x₀ h t =
      (∫ s in 0..t.val, VolterraOperator.extend (variation u x₀ h) s * u s) +
      (∫ s in 0..t.val, VolterraOperator.extend (solution u x₀) s * h s) := by
  have h := congrArg (fun Q : C(Time, A) => Q t) (variation_eq_add_volterra u h x₀)
  simpa only [ContinuousMap.add_apply, volterra_apply] using h

theorem solution_initial (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) (t : Time)
    (ht : t.val = 0) : solution u x₀ t = x₀ := by
  rw [solution_apply_eq, ht, intervalIntegral.integral_same, add_zero]

theorem variation_initial (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) (t : Time)
    (ht : t.val = 0) : variation u x₀ h t = 0 := by
  rw [variation_apply_eq, ht, intervalIntegral.integral_same, intervalIntegral.integral_same,
    add_zero]

theorem eq_variation_of_eq_add_volterra (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A)
    (Y : C(Time, A))
    (hY : Y = volterra u Y + volterra h (solution u x₀)) :
    Y = variation u x₀ h := by
  rw [variation_apply]
  exact eq_resolvent_of_eq_add_volterra u _ Y (hY.trans (add_comm _ _))

#print axioms resolvent_eq_add_volterra
#print axioms eq_resolvent_of_eq_add_volterra
#print axioms solution_apply_eq
#print axioms hasStrictFDerivAt_solution
#print axioms variation_apply_eq
#print axioms eq_variation_of_eq_add_volterra

end Isoholonomic.VolterraSolution
