import Isoholonomic.Frames.ExactMinimum.DirectMinimizer
import Isoholonomic.Frames.ExactMinimum.MeasureModulus

open Filter MeasureTheory
open scoped Topology unitInterval ENNReal

namespace IsoholonomicDirectMinimizer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A unit-interval trajectory stays in the prescribed range and meets both endpoint constraints. -/
def endpointConstraints (S A₀ A₁ : Set F) : Set C(I, F) :=
  {Q | (∀ t, Q t ∈ S) ∧ Q 0 ∈ A₀ ∧ Q 1 ∈ A₁}

/-- On the unit interval, a finite-dimensional bilinear integral evolution admits a least-energy
trajectory whenever the constrained class is nonempty, the range is compact, and the endpoints
are constrained to closed sets. -/
theorem exists_unitInterval_energy_minimizer
    (B : F →L[ℝ] E →L[ℝ] F) (S A₀ A₁ : Set F)
    (hS : IsCompact S) (hA₀ : IsClosed A₀) (hA₁ : IsClosed A₁)
    (hne : ∃ Q ∈ endpointConstraints S A₀ A₁, ∃ u : Lp E 2 (volume : Measure I),
      IsIntegralCurve B Set.Iic (0 : I) Q u) :
    ∃ Q ∈ endpointConstraints S A₀ A₁, ∃ u : Lp E 2 (volume : Measure I),
      IsIntegralCurve B Set.Iic (0 : I) Q u ∧
      ∀ (Q' : C(I, F)) (u' : Lp E 2 (volume : Measure I)),
        Q' ∈ endpointConstraints S A₀ A₁ → IsIntegralCurve B Set.Iic (0 : I) Q' u' →
          ‖u‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hclosed : IsClosed (endpointConstraints S A₀ A₁) :=
    isClosed_range_and_endpoint_constraints S A₀ A₁ hS.isClosed hA₀ hA₁ 0 1
  have hVolume (a b : I) (hab : a ≤ b) :
      (volume : Measure I).real (Set.Iic b \ Set.Iic a) ≤ dist a b := by
    have hs : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
      ext t
      simp [and_comm]
    have hsub : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
    rw [hs, measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal hsub,
      dist_comm a b, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hsub]
  have hBound : BddAbove ((fun x : F => ‖x‖) '' S) := (hS.image continuous_norm).bddAbove
  obtain ⟨M, hM⟩ := hBound
  apply exists_energy_minimizer_of_equicontinuity B Set.Iic (fun _ => measurableSet_Iic) 0
    (endpointConstraints S A₀ A₁) hclosed hne S hS (fun _ h t => h.1 t)
  intro Q u R hQA hEq hR
  apply equicontinuous_of_sqrt_bound _ (‖B‖ * M * R)
  intro n a b
  exact dist_integralCurve_le_sqrt B Set.Iic (fun _ => measurableSet_Iic)
    (fun _ _ h => Set.Iic_subset_Iic.mpr h) hVolume 0 (Q n) (u n) M R
    (fun t => hM ⟨Q n t, (hQA n).1 t, rfl⟩) (hR n) (hEq n) a b

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.exists_unitInterval_energy_minimizer
