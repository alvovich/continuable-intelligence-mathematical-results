import Isoholonomic.Frames.ExactMinimum.UnitIntervalControl

open Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace IsoholonomicDirectMinimizer

local notation "ν" => (volume : Measure I)
local notation "μ" => (volume : Measure ℝ)
local notation "μI" => (Measure.restrict (volume : Measure ℝ) I)

private theorem ae_restricted_unitInterval_iff {p : ℝ → Prop} :
    (∀ᵐ t ∂μI, p t) ↔ ∀ᵐ t : I ∂ν, p (t : ℝ) := by
  rw [← unitInterval.measurePreserving_coe.map_eq]
  exact unitInterval.measurableEmbedding_coe.ae_map_iff

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def intervalL2Representative (u : Lp E 2 ν) : Lp E 2 μI :=
  Classical.choose (exists_restrictedL2_of_unitIntervalL2 u)

private theorem intervalL2Representative_ae (u : Lp E 2 ν) :
    (fun t : I => intervalL2Representative u (t : ℝ)) =ᵐ[ν] u :=
  (Classical.choose_spec (exists_restrictedL2_of_unitIntervalL2 u)).1

private theorem intervalL2Representative_norm (u : Lp E 2 ν) :
    ‖intervalL2Representative u‖ = ‖u‖ :=
  (Classical.choose_spec (exists_restrictedL2_of_unitIntervalL2 u)).2

private theorem restrictedLp_ext {p : ℝ≥0∞} {f g : Lp E p μI}
    (h : (fun t : I => f (t : ℝ)) =ᵐ[ν] fun t : I => g (t : ℝ)) : f = g :=
  Lp.ext ((ae_restricted_unitInterval_iff (p := fun t => f t = g t)).mpr h)

variable [NormedSpace ℝ E]

/-- Transfer a control from the unit-interval subtype to the restricted measure on the real line.
The pullback uniquely determines the result and its (L²) norm is unchanged. -/
noncomputable def unitIntervalToRestrictedL2 : Lp E 2 ν →ₗᵢ[ℝ] Lp E 2 μI where
  toFun := intervalL2Representative
  map_add' u v := by
    apply restrictedLp_ext
    have hadd : (fun t : I => (intervalL2Representative u + intervalL2Representative v) (t : ℝ))
        =ᵐ[ν] fun t : I => intervalL2Representative u (t : ℝ) + intervalL2Representative v (t : ℝ)
          :=
      ae_restricted_unitInterval_iff.mp (Lp.coeFn_add _ _)
    exact (intervalL2Representative_ae (u + v)).trans
      ((Lp.coeFn_add u v).trans (((intervalL2Representative_ae u).add
        (intervalL2Representative_ae v)).symm.trans hadd.symm))
  map_smul' c u := by
    apply restrictedLp_ext
    have hsmul : (fun t : I => (c • intervalL2Representative u) (t : ℝ))
        =ᵐ[ν] fun t : I => c • intervalL2Representative u (t : ℝ) :=
      ae_restricted_unitInterval_iff.mp (Lp.coeFn_smul _ _)
    exact (intervalL2Representative_ae (c • u)).trans
      ((Lp.coeFn_smul c u).trans (((intervalL2Representative_ae u).const_smul c).symm.trans
        hsmul.symm))
  norm_map' := intervalL2Representative_norm

theorem unitIntervalToRestrictedL2_ae (u : Lp E 2 ν) :
    (fun t : I => unitIntervalToRestrictedL2 u (t : ℝ)) =ᵐ[ν] u :=
  intervalL2Representative_ae u

private theorem volume_unitInterval_ne_top : μ I ≠ ⊤ := by simp [Real.volume_Icc]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A bounded linear coupling from unit-interval (L²) controls into ambient (L¹) controls. -/
noncomputable def unitIntervalCoupling (L : E →L[ℝ] A) : Lp E 2 ν →L[ℝ] Lp A 1 μ :=
  (coupleAndExtend L measurableSet_Icc volume_unitInterval_ne_top).comp
    (unitIntervalToRestrictedL2 (E := E)).toContinuousLinearMap

/-- The ambient representative is the pointwise coupling of the restricted representative,
with value zero outside the unit interval. -/
theorem unitIntervalCoupling_ae (L : E →L[ℝ] A) (u : Lp E 2 ν) :
    unitIntervalCoupling L u =ᵐ[μ]
      (I : Set ℝ).indicator (fun t => L (unitIntervalToRestrictedL2 u t)) :=
  coupleAndExtend_ae L measurableSet_Icc volume_unitInterval_ne_top
    (unitIntervalToRestrictedL2 u)

theorem unitIntervalCoupling_ae_on_interval (L : E →L[ℝ] A) (u : Lp E 2 ν) :
    (fun t : I => unitIntervalCoupling L u (t : ℝ)) =ᵐ[ν] fun t => L (u t) := by
  have h : (fun t : I => unitIntervalCoupling L u (t : ℝ)) =ᵐ[ν]
      fun t : I => L (unitIntervalToRestrictedL2 u (t : ℝ)) :=
    ae_restricted_unitInterval_iff.mp (coupleAndExtend_ae_restrict L measurableSet_Icc
      volume_unitInterval_ne_top (unitIntervalToRestrictedL2 u))
  exact h.trans ((unitIntervalToRestrictedL2_ae u).fun_comp L)

theorem unitIntervalCoupling_ae_off_interval (L : E →L[ℝ] A) (u : Lp E 2 ν) :
    ∀ᵐ t ∂μ, t ∉ I → unitIntervalCoupling L u t = 0 := by
  filter_upwards [unitIntervalCoupling_ae L u] with t ht h
  simpa [Set.indicator_of_notMem h] using ht

theorem norm_unitIntervalCoupling_le (L : E →L[ℝ] A) (u : Lp E 2 ν) :
    ‖unitIntervalCoupling L u‖ ≤ ‖L‖ * ‖u‖ := by
  simpa [unitIntervalCoupling, measureReal_def, Real.volume_Icc] using
    norm_coupleAndExtend_le L measurableSet_Icc volume_unitInterval_ne_top
      (unitIntervalToRestrictedL2 u)

theorem opNorm_unitIntervalCoupling_le (L : E →L[ℝ] A) :
    ‖unitIntervalCoupling L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_unitIntervalCoupling_le L)

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.unitIntervalToRestrictedL2_ae
#print axioms IsoholonomicDirectMinimizer.unitIntervalCoupling_ae
#print axioms IsoholonomicDirectMinimizer.unitIntervalCoupling_ae_on_interval
#print axioms IsoholonomicDirectMinimizer.unitIntervalCoupling_ae_off_interval
#print axioms IsoholonomicDirectMinimizer.opNorm_unitIntervalCoupling_le
