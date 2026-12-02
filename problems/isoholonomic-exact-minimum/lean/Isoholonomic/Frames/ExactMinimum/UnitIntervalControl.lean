import Isoholonomic.Frames.ExactMinimum.ControlExtension

open Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace IsoholonomicDirectMinimizer

variable {E : Type*} [NormedAddCommGroup E]

/-- Change the domain from the unit-interval subtype with its volume to the real line with
Lebesgue measure restricted to the interval, preserving the (L²) control norm. -/
theorem exists_restrictedL2_of_unitIntervalL2 (u : Lp E 2 (volume : Measure I)) :
    ∃ g : Lp E 2 ((volume : Measure ℝ).restrict I),
      (fun t : I => g (t : ℝ)) =ᵐ[(volume : Measure I)] u ∧ ‖g‖ = ‖u‖ := by
  let e : I → ℝ := Subtype.val
  have he : MeasurableEmbedding e := unitInterval.measurableEmbedding_coe
  have hp : MeasurePreserving e (volume : Measure I) ((volume : Measure ℝ).restrict I) :=
    unitInterval.measurePreserving_coe
  let ext : ℝ → E := Function.extend e (⇑u) (fun _ => 0)
  have hcomp : ext ∘ e = ⇑u := Function.extend_comp he.injective _ _
  have hmem : MemLp ext 2 ((volume : Measure ℝ).restrict I) := by
    rw [← hp.map_eq, he.memLp_map_measure_iff, hcomp]
    exact Lp.memLp u
  let g := hmem.toLp ext
  refine ⟨g, ?_, ?_⟩
  · have hae : (fun t : I => g (e t)) =ᵐ[(volume : Measure I)] fun t => ext (e t) := by
      apply (he.ae_map_iff (p := fun t => g t = ext t)).mp
      rw [hp.map_eq]
      exact MemLp.coeFn_toLp hmem
    exact hae.trans (EventuallyEq.of_eq hcomp)
  · dsimp only [g]
    rw [Lp.norm_toLp, ← hp.map_eq, he.eLpNorm_map_measure, hcomp, Lp.norm_def]

variable [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Apply a real-linear coupling to an (L²) control on the unit-interval subtype and obtain
an ambient (L¹) control on the real line, with zero value outside the unit interval. -/
theorem exists_coupledAmbientL1_of_unitIntervalL2
    (L : E →L[ℝ] A) (u : Lp E 2 (volume : Measure I)) :
    ∃ c : Lp A 1 (volume : Measure ℝ),
      (fun t : I => c (t : ℝ)) =ᵐ[(volume : Measure I)] (fun t => L (u t)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), t ∉ I → c t = 0) ∧ ‖c‖ ≤ ‖L‖ * ‖u‖ := by
  obtain ⟨g, hgu, hnorm⟩ := exists_restrictedL2_of_unitIntervalL2 u
  have hμI : (volume : Measure ℝ) I ≠ ⊤ := by
    simp [Real.volume_Icc]
  let c := coupleAndExtend L measurableSet_Icc hμI g
  have hc : c =ᵐ[(volume : Measure ℝ).restrict I] fun t => L (g t) :=
    coupleAndExtend_ae_restrict L measurableSet_Icc hμI g
  have hcomp : (fun t : I => c (t : ℝ)) =ᵐ[(volume : Measure I)] fun t => L (g (t : ℝ)) := by
    apply (unitInterval.measurableEmbedding_coe.ae_map_iff (p := fun t => c t = L (g t))).mp
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact hc
  refine ⟨c, hcomp.trans (hgu.fun_comp L), ?_, ?_⟩
  · filter_upwards [coupleAndExtend_ae L measurableSet_Icc hμI g] with t ht hnot
    simpa [Set.indicator_of_notMem hnot] using ht
  · have h := norm_coupleAndExtend_le L measurableSet_Icc hμI g
    simpa [c, hnorm, measureReal_def, Real.volume_Icc] using h

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.exists_restrictedL2_of_unitIntervalL2
#print axioms IsoholonomicDirectMinimizer.exists_coupledAmbientL1_of_unitIntervalL2
