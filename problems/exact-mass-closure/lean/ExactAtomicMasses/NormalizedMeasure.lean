import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Probability normalization by a strictly positive scalar density -/

open MeasureTheory
open scoped ENNReal NNReal

namespace ExactAtomicMasses

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dividing the marked moment vector by its normalization and weighting the measure
by that same normalization gives the exact probability barycenter. -/
theorem exists_normalizing_probability {ν : Measure X} {a : X → ℝ}
    (ha : Integrable a ν) (hapos : ∀ᵐ x ∂ν, 0 < a x)
    {c : ℝ} (hc : 0 < c) (hca : (∫ x, a x ∂ν) = c)
    {F : X → E} (hF : Integrable F ν) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ ν ∧
      Integrable (fun x => (a x)⁻¹ • F x) μ ∧
      (∫ x, (a x)⁻¹ • F x ∂μ) = c⁻¹ • ∫ x, F x ∂ν := by
  let w : X → ℝ≥0 := fun x => (c⁻¹ * a x).toNNReal
  let μ := ν.withDensity (fun x => w x)
  have hwa : AEMeasurable w ν := (ha.aemeasurable.const_mul c⁻¹).real_toNNReal
  have hw : (fun x => (w x : ℝ)) =ᵐ[ν] fun x => c⁻¹ * a x := by
    filter_upwards [hapos] with x hx
    exact Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hc.le) hx.le)
  have hwmass : (∫ x, (w x : ℝ) ∂ν) = 1 := by
    rw [integral_congr_ae hw, integral_const_mul, hca, inv_mul_cancel₀ hc.ne']
  have hmass : IsProbabilityMeasure μ := by
    have hwi : Integrable (fun x => (w x : ℝ)) ν :=
      (ha.const_mul c⁻¹).congr hw.symm
    constructor
    change ν.withDensity (fun x => (w x : ℝ≥0∞)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have he := ofReal_integral_eq_lintegral_ofReal hwi
      (Filter.Eventually.of_forall fun x => (w x).2)
    simpa only [hwmass, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal] using he.symm
  have hac : μ ≪ ν := withDensity_absolutelyContinuous _ _
  let G : X → E := fun x => (a x)⁻¹ • F x
  have heq : (fun x => (w x : ℝ) • G x) =ᵐ[ν] fun x => c⁻¹ • F x := by
    filter_upwards [hw, hapos] with x hx hax
    change (w x : ℝ) • ((a x)⁻¹ • F x) = _
    rw [hx, smul_smul, mul_assoc, mul_inv_cancel₀ hax.ne', mul_one]
  refine ⟨μ, hmass, hac, ?_, ?_⟩
  · exact (integrable_withDensity_iff_integrable_smul₀ hwa).mpr
      ((hF.smul (c⁻¹ : ℝ)).congr heq.symm)
  · change (∫ x, G x ∂μ) = _
    rw [integral_withDensity_eq_integral_smul₀ hwa]
    change (∫ x, (w x : ℝ) • G x ∂ν) = _
    rw [integral_congr_ae heq, integral_smul]

end ExactAtomicMasses
