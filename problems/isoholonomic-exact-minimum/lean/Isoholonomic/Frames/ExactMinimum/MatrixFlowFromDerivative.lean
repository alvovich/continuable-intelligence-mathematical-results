import Isoholonomic.Frames.ExactMinimum.MatrixControlFlow

/-! Characterize the concrete matrix flow by its absolutely continuous body equation. -/

namespace Isoholonomic.MatrixFlowFromDerivative

open Matrix Set MeasureTheory Filter
open Isoholonomic.ControlModel Isoholonomic.MatrixControlFlow IsoholonomicDirectMinimizer
open Isoholonomic.ControlPath Isoholonomic.VolterraOperator Isoholonomic.VolterraSolution
open Isoholonomic.VolterraControlPath
open scoped Matrix.Norms.Frobenius Interval unitInterval

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]

/-- An absolutely continuous path satisfying the body equation almost everywhere
is the concrete Volterra trajectory of its (L²) control on the whole unit interval. -/
theorem eq_flow_of_ae_deriv {Q : ℝ → Ambient κ ν} {x : ℝ → Coupling κ ν}
    (u : Control κ ν) (hAC : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → HasDerivAt Q (Q t * body (x t)) t)
    (hu : (fun t : I => u t) =ᵐ[(volume : Measure I)] fun t : I => x (t : ℝ))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Q t = extendedSolution (ambientControl u) (Q 0) t := by
  let L := bodyCLM (κ := κ) (ν := ν)
  have h₁ := unitIntervalCoupling_ae_on_interval L u
  have huI : (fun t : I => ambientControl u (t : ℝ)) =ᵐ[(volume : Measure I)]
      fun t : I => body (x (t : ℝ)) := by
    filter_upwards [h₁, hu] with s h₁s hus
    change ambientControl u (s : ℝ) = L (x (s : ℝ))
    change ambientControl u (s : ℝ) = L (u s) at h₁s
    exact h₁s.trans (congrArg L hus)
  have huR : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ambientControl u s = body (x s) := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [← unitInterval.measurePreserving_coe.map_eq]
    exact unitInterval.measurableEmbedding_coe.ae_map_iff.mpr huI
  let R := (⟨fun s : Time => Q (s : ℝ), by
    apply ContinuousOn.domRestrict
    have hc := hAC.continuousOn
    rw [uIcc_of_le zero_le_one] at hc
    exact hc⟩ : @ContinuousMap Time (Ambient κ ν) inferInstance
      (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace
        (self := MetricSpace.toPseudoMetricSpace (self := NormedAddCommGroup.toMetricSpace)))))
  let f : ℝ → Ambient κ ν := fun s => VolterraOperator.extend R s * ambientControl u s
  have hf := integrable_product R (ambientControl u)
  have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      VolterraOperator.extend R s = Q s := by
    rw [VolterraOperator.extend, projIcc_of_mem _ hs]
    rfl
  have hEq : ∀ s : Time, R s = Q 0 + volterra (ambientControl u) R s := by
    intro s
    have hsub : uIcc (0 : ℝ) (s : ℝ) ⊆ Icc 0 1 := by
      rw [uIcc_of_le s.property.1]
      exact fun v hv => ⟨hv.1, hv.2.trans s.property.2⟩
    have hACs : AbsolutelyContinuousOnInterval Q 0 (s : ℝ) :=
      hAC.mono (by simpa only [uIcc_of_le zero_le_one] using hsub)
    have hDs : ∀ᵐ v : ℝ, v ∈ uIcc (0 : ℝ) (s : ℝ) → HasDerivAt Q (f v) v := by
      filter_upwards [hD, huR] with v hDv huv hvs
      have hv := hsub hvs
      rw [show f v = Q v * body (x v) from
        congrArg₂ (· * ·) (hR v hv) (huv hv)]
      exact hDv (by simpa only [uIcc_of_le zero_le_one] using hv)
    have h := integral_eq_sub_of_ac hACs hf hDs
    have hs : Q (s : ℝ) = Q 0 + ∫ v in 0..(s : ℝ), f v := by rw [h]; abel
    exact hs.trans (congrArg (Q 0 + ·) (volterra_apply (ambientControl u) R s).symm)
  have hsol : R = solution (ambientControl u) (Q 0) := by
    apply eq_resolvent_of_eq_add_volterra
    apply ContinuousMap.ext
    exact hEq
  rw [extendedSolution_eq (ambientControl u) (Q 0) ⟨t, ht⟩, ← hsol]
  rfl

/-- The terminal value of an absolutely continuous body trajectory starting at
the identity agrees with the concrete matrix endpoint. -/
theorem endpoint_eq_of_ae_deriv {Q : ℝ → Ambient κ ν} {x : ℝ → Coupling κ ν}
    (u : Control κ ν) (h₀ : Q 0 = 1) (hAC : AbsolutelyContinuousOnInterval Q 0 1)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → HasDerivAt Q (Q t * body (x t)) t)
    (hu : (fun t : I => u t) =ᵐ[(volume : Measure I)] fun t : I => x (t : ℝ)) :
    Q 1 = matrixEndpoint 1 u := by
  rw [eq_flow_of_ae_deriv u hAC hD hu 1 (right_mem_Icc.mpr zero_le_one), h₀,
    extendedSolution_terminal, matrixEndpoint]

#print axioms eq_flow_of_ae_deriv
#print axioms endpoint_eq_of_ae_deriv

end Isoholonomic.MatrixFlowFromDerivative
