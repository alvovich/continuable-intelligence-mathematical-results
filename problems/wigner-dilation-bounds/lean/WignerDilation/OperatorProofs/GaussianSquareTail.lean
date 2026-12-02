import WignerDilation.OperatorProofs.GaussianSquare

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ProbabilityTheory

noncomputable section

private theorem weighted_gaussian_square (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc]
  rw [← Real.exp_add]
  congr 2
  ring

/-- Integrability of the exponential of a squared standard Gaussian below its exact threshold. -/
theorem integrable_exp_gaussian_sq (t : ℝ) (ht : t < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, weighted_gaussian_square]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul _

/-- Exact moment generating function of the square of a standard Gaussian. -/
theorem mgf_gaussian_sq (t : ℝ) (ht : t < 1 / 2) :
    mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) t = (Real.sqrt (1 - 2 * t))⁻¹ := by
  rw [mgf, integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp_rw [smul_eq_mul, weighted_gaussian_square]
  rw [integral_const_mul, integral_gaussian]
  have hh : 0 < (1 / 2 : ℝ) - t := sub_pos.mpr ht
  have hπ : 0 < 2 * Real.pi := by positivity
  have hq : 0 < 1 - 2 * t := by linarith
  have hd : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
    field_simp
  rw [hd, Real.sqrt_div hπ.le]
  field_simp

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
  {μ : Measure Ω} {Z : κ → Ω → ℝ}

/-- The exact moment generating function of a sum of independent squares. -/
theorem mgf_sum_gaussian_sq (hi : iIndepFun Z μ)
    (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (t : ℝ) (ht : t < 1 / 2) :
    mgf (fun ω ↦ ∑ i, Z i ω ^ 2) μ t =
      ((Real.sqrt (1 - 2 * t))⁻¹) ^ Fintype.card κ := by
  let X (i : κ) (ω : Ω) := Z i ω ^ 2
  have hm (i : κ) : AEMeasurable (X i) μ := (hz i).aemeasurable.pow_const 2
  have hI : iIndepFun X μ := hi.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hM (i : κ) : mgf (X i) μ t = (Real.sqrt (1 - 2 * t))⁻¹ := by
    rw [← mgf_gaussian_sq t ht]
    exact (hz i).integral_comp (f := fun x : ℝ ↦ Real.exp (t * x ^ 2)) (by fun_prop)
  have he : (fun ω ↦ ∑ i, Z i ω ^ 2) = ∑ i, X i := by
    funext ω
    simp only [Finset.sum_apply, X]
  rw [he, hI.mgf_sum₀ hm]
  simp_rw [hM]
  simp

omit [Fintype κ] in
private theorem exp_gaussian_sq_comp_integrable (i : κ)
    (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (t : ℝ) (ht : t < 1 / 2) :
    Integrable (fun ω ↦ Real.exp (t * Z i ω ^ 2)) μ := by
  let f (x : ℝ) := Real.exp (t * x ^ 2)
  have hm : AEStronglyMeasurable f ((μ.map (Z i))) :=
    (show Measurable f by unfold f; fun_prop).aestronglyMeasurable
  have hf : Integrable f (μ.map (Z i)) := by
    rw [(hz i).map_eq]
    exact integrable_exp_gaussian_sq t ht
  exact hf.comp_aemeasurable (hz i).aemeasurable

/-- A cardinality-sensitive Chernoff bound for the sum of independent standard Gaussian squares. -/
theorem measure_sum_gaussian_sq_ge_le (hi : iIndepFun Z μ)
    (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) (a t : ℝ) (ht₀ : 0 ≤ t)
    (ht : t < 1 / 2) :
    μ.real {ω | a ≤ ∑ i, Z i ω ^ 2} ≤
      Real.exp (-t * a) * ((Real.sqrt (1 - 2 * t))⁻¹) ^ Fintype.card κ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let X (i : κ) (ω : Ω) := Z i ω ^ 2
  have hI : iIndepFun X μ := hi.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hm (i : κ) : AEMeasurable (X i) μ := (hz i).aemeasurable.pow_const 2
  have hInt' (s : Finset κ) : Integrable (fun ω ↦ Real.exp (t * ((∑ i ∈ s, X i) ω))) μ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hNot hIH =>
      rw [Finset.sum_insert hNot]
      exact IndepFun.integrable_exp_mul_add
        (hI.indepFun_finsetSum_of_notMem₀ hm hNot).symm
        (exp_gaussian_sq_comp_integrable i hz t ht) hIH
  have hInt : Integrable (fun ω ↦ Real.exp (t * (∑ i, X i ω))) μ := by
    simpa only [Finset.sum_apply] using hInt' Finset.univ
  exact (measure_ge_le_exp_mul_mgf a ht₀ hInt).trans_eq (by rw [mgf_sum_gaussian_sq hi hz t ht])

end

end WignerDilation.OperatorProofs
