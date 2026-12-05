import Mathlib

set_option autoImplicit false

/-!
# The overlap of two weighted unit Gaussians in closed form

`∫ min (α φ(z), β φ(z - d)) dz = α Φ̄(z*) + β Φ(z* - d)` with `z* = d/2 + (ln α - ln β)/d`,
written with the laws `N(0, 1)` and `N(d, 1)`.
-/

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

theorem weighted_pdf (α μ z : ℝ) (hα : 0 < α) :
    α * gaussianPDFReal μ 1 z = (√(2 * π))⁻¹ * rexp (log α - (z - μ) ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, Real.exp_sub, Real.exp_log hα]
  rw [show -(z - μ) ^ 2 / 2 = -((z - μ) ^ 2 / 2) by ring, Real.exp_neg]
  field_simp

/-- Above `z*` the left weight is the smaller one. -/
theorem weighted_le_of_ge {α β d z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hz : d / 2 + (log α - log β) / d ≤ z) :
    α * gaussianPDFReal 0 1 z ≤ β * gaussianPDFReal d 1 z := by
  rw [weighted_pdf α 0 z hα, weighted_pdf β d z hβ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : d * (d / 2 + (log α - log β) / d) ≤ d * z := mul_le_mul_of_nonneg_left hz hd.le
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at this
  nlinarith

/-- Below `z*` the right weight is the smaller one. -/
theorem weighted_ge_of_le {α β d z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hz : z ≤ d / 2 + (log α - log β) / d) :
    β * gaussianPDFReal d 1 z ≤ α * gaussianPDFReal 0 1 z := by
  rw [weighted_pdf α 0 z hα, weighted_pdf β d z hβ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : d * z ≤ d * (d / 2 + (log α - log β) / d) := mul_le_mul_of_nonneg_left hz hd.le
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at this
  nlinarith

/-- The closed form of the overlap integral. -/
theorem lintegral_min_weighted (α β d : ℝ) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) :
    ∫⁻ z, min (ENNReal.ofReal (α * gaussianPDFReal 0 1 z))
        (ENNReal.ofReal (β * gaussianPDFReal d 1 z)) =
      ENNReal.ofReal α * gaussianReal 0 1 (Set.Ioi (d / 2 + (log α - log β) / d)) +
        ENNReal.ofReal β * gaussianReal d 1 (Set.Iic (d / 2 + (log α - log β) / d)) := by
  set zs := d / 2 + (log α - log β) / d with hzs
  rw [← lintegral_add_compl _ (measurableSet_Ioi : MeasurableSet (Set.Ioi zs)), Set.compl_Ioi]
  have h1 : ∫⁻ z in Set.Ioi zs, min (ENNReal.ofReal (α * gaussianPDFReal 0 1 z))
      (ENNReal.ofReal (β * gaussianPDFReal d 1 z)) =
      ∫⁻ z in Set.Ioi zs, ENNReal.ofReal α * gaussianPDF 0 1 z := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [min_eq_left (ENNReal.ofReal_le_ofReal (weighted_le_of_ge hα hβ hd (le_of_lt hz))),
      ENNReal.ofReal_mul hα.le]
    rfl
  have h2 : ∫⁻ z in Set.Iic zs, min (ENNReal.ofReal (α * gaussianPDFReal 0 1 z))
      (ENNReal.ofReal (β * gaussianPDFReal d 1 z)) =
      ∫⁻ z in Set.Iic zs, ENNReal.ofReal β * gaussianPDF d 1 z := by
    refine setLIntegral_congr_fun measurableSet_Iic fun z hz ↦ ?_
    rw [min_eq_right (ENNReal.ofReal_le_ofReal (weighted_ge_of_le hα hβ hd hz)),
      ENNReal.ofReal_mul hβ.le]
    rfl
  rw [h1, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gaussianReal_apply 0 one_ne_zero,
    gaussianReal_apply d one_ne_zero]

end WitsenhausenRate
