import SubsampledGaussian.Signs

/-!
# The tail of the product likelihood ratio

The sum of `k ≥ 2` independent Gaussian coordinates has a larger spread than one coordinate.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace SubsampledGaussian

/-- The law of the sum of the coordinates. -/
theorem map_sum_stdPow (k : ℕ) :
    (stdPow k).map (fun x => ∑ i, x i) = gaussianReal 0 (k : ℝ≥0) := by
  have hm : Measurable fun x : Fin k → ℝ => ∑ i, x i := by fun_prop
  have : IsProbabilityMeasure ((stdPow k).map fun x => ∑ i, x i) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I)).aestronglyMeasurable]
  have h : ∀ x : Fin k → ℝ, Complex.exp (t * ((∑ i, x i : ℝ) : ℂ) * Complex.I)
      = ∏ i, Complex.exp (t * x i * Complex.I) := fun x => by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [h]
  unfold stdPow EhrhardInterface.stdGaussian
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin k) (x : ℝ) => Complex.exp (t * x * Complex.I)),
    Finset.prod_const, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_nat_mul, Finset.card_univ, Fintype.card_fin]
  congr 1
  push_cast
  ring

theorem real_sum_le {k : ℕ} (hk : 0 < k) (y : ℝ) :
    (stdPow k).real {x | ∑ i, x i ≤ y} = Phi (y / √k) := by
  have hm : Measurable fun x : Fin k → ℝ => ∑ i, x i := by fun_prop
  have hk0 : (0 : ℝ) < √k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have h1 : (gaussianReal 0 (k : ℝ≥0)).map (fun x => x / √k) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    have : (0 : ℝ) < k := by exact_mod_cast hk
    simp [Real.sq_sqrt this.le, this.ne']
  rw [Phi_eq, ← h1, map_measureReal_apply (by fun_prop) measurableSet_Iic, ← map_sum_stdPow,
    map_measureReal_apply hm (measurableSet_Iic.preimage (by fun_prop))]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
  rw [div_le_div_iff_of_pos_right hk0]

/-- The distribution function of the log-likelihood is bounded by a Gaussian one of slope
`1 / (b √k)`. -/
theorem real_logLik_le {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k)
    (r : ℝ) : (stdPow k).real {x | logLik γ b k x ≤ r}
      ≤ Phi ((r - k * (Real.log γ - b ^ 2 / 2)) / b / √k) := by
  rw [← real_sum_le hk]
  refine measureReal_mono fun x hx => ?_
  have hx' : logLik γ b k x ≤ r := hx
  have hi : ∀ i, Real.log γ + (b * x i - b ^ 2 / 2) ≤ ell γ b (x i) := fun i => by
    rw [ell, ← Real.log_exp (b * x i - b ^ 2 / 2), ← Real.log_mul h0.ne' (Real.exp_pos _).ne']
    refine Real.log_le_log (mul_pos h0 (Real.exp_pos _)) ?_
    have : 0 ≤ 1 - γ := by linarith
    rw [mix, lik]
    linarith
  have hs : ∑ i, (Real.log γ + (b * x i - b ^ 2 / 2)) ≤ logLik γ b k x :=
    Finset.sum_le_sum fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change ∑ i, x i ≤ _
  rw [le_div_iff₀ hb]
  linarith

/-- `D > 0` near infinity. -/
theorem tailGap_pos_of_large {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) {b : ℝ} (hb : 0 < b) {k : ℕ}
    (hk : 1 < k) : ∃ t₁, ∀ t, t₁ < t → 0 < tailGap γ b k b t := by
  have hk1 : 1 < √(k : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hk)
  have hk0 : 0 < √(k : ℝ) := zero_lt_one.trans hk1
  set q : ℝ := √(k : ℝ) with hq
  set C : ℝ := k * (Real.log γ - b ^ 2 / 2) with hC
  have hev : ∀ᶠ r : ℝ in atTop, (r - C) / b / q < b⁻¹ * r + b / 2 := by
    filter_upwards [eventually_gt_atTop (-C / (q - 1))] with r hr
    have h2 : -C < r * (q - 1) := (div_lt_iff₀ (by linarith)).mp hr
    rw [div_div, div_lt_iff₀ (mul_pos hb hk0)]
    have h3 : (b⁻¹ * r + b / 2) * (b * q) = r * q + b ^ 2 / 2 * q := by
      field_simp
    rw [h3]
    have : 0 < b ^ 2 / 2 * q := by positivity
    linarith
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually hev).and
    (eventually_gt_atTop 0))
  refine ⟨t₁, fun t ht => ?_⟩
  obtain ⟨h2, h3⟩ := ht₁ t ht.le
  rw [tailGap_eq h0 h1 b k hb h3, sub_pos]
  exact (real_logLik_le h0 h1 hb (zero_lt_one.trans hk) _).trans_lt (Phi_strictMono h2)

end SubsampledGaussian
