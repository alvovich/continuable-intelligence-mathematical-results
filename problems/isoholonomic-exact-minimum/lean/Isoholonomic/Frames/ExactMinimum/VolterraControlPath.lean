import Isoholonomic.Frames.ExactMinimum.VolterraSolution
import Isoholonomic.Frames.ExactMinimum.ControlPath
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Absolutely continuous Volterra trajectories

The continuous solution and its control derivative satisfy the body equations
almost everywhere. This yields unitarity and an ambient formula for the terminal variation.
-/

noncomputable section

namespace Isoholonomic.VolterraControlPath

open MeasureTheory Filter Set VolterraOperator VolterraSolution ControlPath
open scoped ENNReal Interval Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- Matching an integral equation on the unit interval gives absolute continuity and
the differential equation almost everywhere on that interval. -/
private theorem ac_ae_of_integral_eq {f Q : ℝ → A} (x₀ : A)
    (hf : Integrable f) (hEq : ∀ t ∈ Time, Q t = x₀ + ∫ s in 0..t, f s) :
    AbsolutelyContinuousOnInterval Q 0 1 ∧
      (∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (f t) t) := by
  have hI : uIcc (0 : ℝ) 1 = Time := uIcc_of_le zero_le_one
  constructor
  · apply ac_of_dist_le (ac_integral hf (0 : ℝ) 1)
    intro s hs t ht
    rw [hEq s (hI ▸ hs), hEq t (hI ▸ ht)]
    simp
  · filter_upwards [(hf.intervalIntegrable (a := 0) (b := 1)).ae_hasDerivAt_integral,
        (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t ht h0 h1 hmem
    have hderiv := (ht hmem 0 left_mem_uIcc).const_add x₀
    have hmem' : t ∈ Time := hI ▸ hmem
    have hnhds : Time ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_le_of_ne hmem'.1 (Ne.symm h0)) (lt_of_le_of_ne hmem'.2 h1)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    exact hEq s hs

/-- The clamped extension of the trajectory to the real line. -/
def extendedSolution (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) : ℝ → A :=
  VolterraOperator.extend (solution u x₀)

/-- The clamped extension of the first variation to the real line. -/
def extendedVariation (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) : ℝ → A :=
  VolterraOperator.extend (variation u x₀ h)

theorem extendedSolution_eq (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A)
    (t : Time) : extendedSolution u x₀ t.val = solution u x₀ t := by
  rw [extendedSolution, VolterraOperator.extend, Set.projIcc_of_mem _ t.property]

theorem extendedVariation_eq (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A)
    (t : Time) : extendedVariation u h x₀ t.val = variation u x₀ h t := by
  rw [extendedVariation, VolterraOperator.extend, Set.projIcc_of_mem _ t.property]

/-- The Volterra trajectory is absolutely continuous and obeys `Q' = Q u` a.e. -/
theorem solution_ac_ae (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    AbsolutelyContinuousOnInterval (extendedSolution u x₀) 0 1 ∧
      (∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
        HasDerivAt (extendedSolution u x₀) (extendedSolution u x₀ t * u t) t) := by
  apply ac_ae_of_integral_eq x₀ (integrable_product (solution u x₀) u)
  intro t ht
  rw [extendedSolution_eq u x₀ ⟨t, ht⟩]
  exact solution_apply_eq u x₀ ⟨t, ht⟩

/-- The first variation is absolutely continuous and obeys `Y' = Y u + Q h` a.e. -/
theorem variation_ac_ae (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    AbsolutelyContinuousOnInterval (extendedVariation u h x₀) 0 1 ∧
      (∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
        HasDerivAt (extendedVariation u h x₀)
          (extendedVariation u h x₀ t * u t + extendedSolution u x₀ t * h t) t) := by
  have hYu := integrable_product (variation u x₀ h) u
  have hQh := integrable_product (solution u x₀) h
  apply ac_ae_of_integral_eq 0 (hYu.add hQh)
  intro t ht
  rw [extendedVariation_eq u h x₀ ⟨t, ht⟩, zero_add]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add hYu.intervalIntegrable hQh.intervalIntegrable]
  exact variation_apply_eq u h x₀ ⟨t, ht⟩

private def initialTime : Time := ⟨0, left_mem_Icc.mpr zero_le_one⟩

private def terminalTime : Time := ⟨1, right_mem_Icc.mpr zero_le_one⟩

@[simp] theorem extendedSolution_initial (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    extendedSolution u x₀ 0 = x₀ :=
  (extendedSolution_eq u x₀ initialTime).trans (solution_initial u x₀ initialTime rfl)

@[simp] theorem extendedVariation_initial (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    extendedVariation u h x₀ 0 = 0 :=
  (extendedVariation_eq u h x₀ initialTime).trans (variation_initial u h x₀ initialTime rfl)

/-- The endpoint map obtained by evaluating the trajectory at time one. -/
def endpoint (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) : A :=
  solution u x₀ terminalTime

/-- The continuous linear derivative of the endpoint in the ambient normed space. -/
def endpointDerivative (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    Lp A 1 (volume : Measure ℝ) →L[ℝ] A :=
  (ContinuousMap.evalCLM ℝ terminalTime).comp (variation u x₀)

theorem hasStrictFDerivAt_endpoint (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    HasStrictFDerivAt (fun w => endpoint w x₀) (endpointDerivative u x₀) u :=
  (ContinuousMap.evalCLM ℝ terminalTime).hasStrictFDerivAt.comp u
    (hasStrictFDerivAt_solution u x₀)

theorem extendedSolution_terminal (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    extendedSolution u x₀ 1 = endpoint u x₀ :=
  extendedSolution_eq u x₀ terminalTime

theorem extendedVariation_terminal (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    extendedVariation u h x₀ 1 = endpointDerivative u x₀ h :=
  extendedVariation_eq u h x₀ terminalTime

section Star

variable [StarRing A] [StarModule ℝ A] [NormedStarGroup A]

/-- A skew-adjoint control preserves `Q Q⋆ = 1`. -/
theorem solution_right_unitary (u : Lp A 1 (volume : Measure ℝ)) (x₀ : A)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → star (u t) = -u t)
    (hx₀ : x₀ * star x₀ = 1) :
    ∀ t ∈ uIcc (0 : ℝ) 1, extendedSolution u x₀ t * star (extendedSolution u x₀ t) = 1 := by
  obtain ⟨hAC, hD⟩ := solution_ac_ae u x₀
  exact right_unitary_of_skew_control hAC hD hu (by simpa using hx₀)

omit [StarModule ℝ A] in
theorem integrable_transport (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A) :
    Integrable (fun t : ℝ => extendedSolution u x₀ t * h t * star (extendedSolution u x₀ t)) := by
  let Q := solution u x₀
  have hQh := integrable_product Q h
  have hStar : AEStronglyMeasurable (fun t : ℝ => star (extendedSolution u x₀ t)) volume :=
    (continuous_extend Q).star.aestronglyMeasurable
  refine (hQh.norm.const_mul ‖Q‖).mono' (hQh.aestronglyMeasurable.mul hStar) ?_
  exact Eventually.of_forall fun t => (norm_mul_le _ _).trans (by
    rw [norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_right (Q.norm_coe_le_norm _) (norm_nonneg _))

/-- Transport the ambient endpoint derivative to the identity by the terminal adjoint. -/
theorem endpointDerivative_mul_star (u h : Lp A 1 (volume : Measure ℝ)) (x₀ : A)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → star (u t) = -u t) :
    endpointDerivative u x₀ h * star (endpoint u x₀) =
      ∫ t in 0..1, extendedSolution u x₀ t * h t * star (extendedSolution u x₀ t) := by
  obtain ⟨hQ, hQ'⟩ := solution_ac_ae u x₀
  obtain ⟨hY, hY'⟩ := variation_ac_ae u h x₀
  have hterm := terminal_variation hQ hY hQ' hY' hu (integrable_transport u h x₀)
    (extendedVariation_initial u h x₀)
  simpa only [extendedSolution_terminal, extendedVariation_terminal] using hterm

end Star

section Matrices

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trajectory of a skew-adjoint matrix control remains in the unitary group. -/
theorem matrix_solution_unitary
    (u : Lp (Matrix ι ι ℂ) 1 (volume : Measure ℝ)) (x₀ : Matrix ι ι ℂ)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → star (u t) = -u t)
    (hx₀ : x₀ ∈ unitary (Matrix ι ι ℂ)) (t : ℝ) (ht : t ∈ uIcc 0 1) :
    extendedSolution u x₀ t ∈ unitary (Matrix ι ι ℂ) := by
  have h := solution_right_unitary u x₀ hu (Unitary.mem_iff.mp hx₀).2 t ht
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩

/-- Formula for the endpoint derivative before right translation. -/
theorem matrix_endpointDerivative_eq_integral_mul_endpoint
    (u h : Lp (Matrix ι ι ℂ) 1 (volume : Measure ℝ)) (x₀ : Matrix ι ι ℂ)
    (hu : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → star (u t) = -u t)
    (hx₀ : x₀ ∈ unitary (Matrix ι ι ℂ)) :
    endpointDerivative u x₀ h =
      (∫ t in 0..1, extendedSolution u x₀ t * h t * star (extendedSolution u x₀ t)) *
        endpoint u x₀ := by
  have hU := matrix_solution_unitary u x₀ hu hx₀ 1 right_mem_uIcc
  rw [extendedSolution_terminal] at hU
  have hleft := (Unitary.mem_iff.mp hU).1
  calc
    endpointDerivative u x₀ h =
      (endpointDerivative u x₀ h * star (endpoint u x₀)) * endpoint u x₀ := by
        rw [mul_assoc, hleft, mul_one]
    _ = _ := by rw [endpointDerivative_mul_star u h x₀ hu]

end Matrices

#print axioms solution_ac_ae
#print axioms variation_ac_ae
#print axioms hasStrictFDerivAt_endpoint
#print axioms solution_right_unitary
#print axioms endpointDerivative_mul_star
#print axioms matrix_solution_unitary
#print axioms matrix_endpointDerivative_eq_integral_mul_endpoint

end Isoholonomic.VolterraControlPath
