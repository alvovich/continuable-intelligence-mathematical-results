import Mathlib

set_option autoImplicit false

namespace WitsenhausenRate

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

theorem integrable_exp_mul_gaussian (v : ℝ≥0) (X : ℝ → ℝ)
    (hX : (gaussianReal 0 v).map X = gaussianReal 0 v) (t : ℝ) :
    Integrable (fun x ↦ rexp (t * X x)) (gaussianReal 0 v) := by
  by_contra h
  have h1 : mgf X (gaussianReal 0 v) t = 0 := by
    simp only [mgf]
    exact integral_undef h
  rw [mgf_gaussianReal hX] at h1
  exact (Real.exp_pos _).ne' h1

theorem chernoff_gaussian (v : ℝ≥0) (hv : v ≠ 0) (X : ℝ → ℝ)
    (hX : (gaussianReal 0 v).map X = gaussianReal 0 v) {y : ℝ} (hy : 0 ≤ y) :
    (gaussianReal 0 v).real {x | y ≤ X x} ≤ rexp (-y ^ 2 / (2 * v)) := by
  have hvpos : (0 : ℝ) < v := by positivity
  have ht : 0 ≤ y / v := div_nonneg hy hvpos.le
  have h := measure_ge_le_exp_mul_mgf (X := X) (μ := gaussianReal 0 v) y ht
    (integrable_exp_mul_gaussian v X hX _)
  rw [mgf_gaussianReal hX, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

theorem map_neg_gaussian (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
  rw [gaussianReal_map_neg, neg_zero]

theorem map_id_gaussian (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x ↦ x) = gaussianReal 0 v := Measure.map_id'

/-- Two-sided Chernoff bound: `P(|X| ≥ y) ≤ 2 exp (-y² / (2 v))` for `X ~ N(0, v)`. -/
theorem abs_tail_le (v : ℝ≥0) (hv : v ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    gaussianReal 0 v {x | y ≤ |x|} ≤ ENNReal.ofReal (2 * rexp (-y ^ 2 / (2 * v))) := by
  have hsub : {x : ℝ | y ≤ |x|} ⊆ {x | y ≤ x} ∪ {x | y ≤ -x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_abs'.mp hx with h | h
    · right; simp only [Set.mem_ofPred_eq]; linarith
    · left; exact h
  have h1 := chernoff_gaussian v hv (fun x ↦ x) (map_id_gaussian v) hy
  have h2 := chernoff_gaussian v hv (fun x ↦ -x) (map_neg_gaussian v) hy
  calc gaussianReal 0 v {x | y ≤ |x|}
      ≤ gaussianReal 0 v ({x | y ≤ x} ∪ {x | y ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 v {x | y ≤ x} + gaussianReal 0 v {x | y ≤ -x} := measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x | y ≤ x}) +
          ENNReal.ofReal ((gaussianReal 0 v).real {x | y ≤ -x}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (rexp (-y ^ 2 / (2 * v))) + ENNReal.ofReal (rexp (-y ^ 2 / (2 * v))) := by
        gcongr
    _ = ENNReal.ofReal (2 * rexp (-y ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        ring_nf

/-- Lower bound on a Gaussian tail: `P(X ≥ y) ≥ exp (-(y + σ)² / (2 σ²)) / 3` for `X ~ N(0, σ²)`,
`y ≥ 0`, from the density on `[y, y + σ]`. -/
theorem tail_ge (σ : ℝ) (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (rexp (-(y + σ) ^ 2 / (2 * σ ^ 2)) / 3) ≤
      gaussianReal 0 (σ ^ 2).toNNReal {x | y ≤ x} := by
  set v : ℝ≥0 := (σ ^ 2).toNNReal with hvdef
  have hvR : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := by rw [h]; rfl
    exact (pow_pos hσ 2).ne' (hvR ▸ this)
  rw [gaussianReal_apply 0 hv]
  have hsub : Set.Icc y (y + σ) ⊆ {x | y ≤ x} := fun x hx ↦ hx.1
  have hmono : ∀ x ∈ Set.Icc y (y + σ),
      ENNReal.ofReal (gaussianPDFReal 0 v (y + σ)) ≤ gaussianPDF 0 v x := by
    intro x hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, sub_zero]
    gcongr <;> nlinarith [hx.1, hx.2]
  calc ENNReal.ofReal (rexp (-(y + σ) ^ 2 / (2 * σ ^ 2)) / 3)
      ≤ ENNReal.ofReal (gaussianPDFReal 0 v (y + σ)) * volume (Set.Icc y (y + σ)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        apply ENNReal.ofReal_le_ofReal
        simp only [gaussianPDFReal, sub_zero, hvR]
        have hs : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
        rw [hs, show y + σ - y = σ by ring]
        have h2pi : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]
          nlinarith [Real.pi_lt_d2]
        have hpos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
        have he := Real.exp_pos (-(y + σ) ^ 2 / (2 * σ ^ 2))
        have key : ∀ E : ℝ, 0 ≤ E → E / 3 ≤ (√(2 * π) * σ)⁻¹ * E * σ := by
          intro E hE
          rw [show (√(2 * π) * σ)⁻¹ * E * σ = E / √(2 * π) by field_simp]
          exact div_le_div_of_nonneg_left hE hpos h2pi
        exact key _ (Real.exp_pos _).le
    _ = ∫⁻ _ in Set.Icc y (y + σ), ENNReal.ofReal (gaussianPDFReal 0 v (y + σ)) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in Set.Icc y (y + σ), gaussianPDF 0 v x :=
        setLIntegral_mono (measurable_gaussianPDF 0 v) hmono
    _ ≤ ∫⁻ x in {x | y ≤ x}, gaussianPDF 0 v x := lintegral_mono_set hsub

/-- `Φ̄(y) ≥ φ(y + 1)` for `y ≥ 0`: the standard Gaussian tail dominates the density one unit
further out (the density on `[y, y + 1]` is at least its value at `y + 1`). -/
theorem std_tail_ge_pdf {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (y + 1)) ≤ gaussianReal 0 1 {x | y ≤ x} := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hsub : Set.Icc y (y + 1) ⊆ {x | y ≤ x} := fun x hx ↦ hx.1
  have hmono : ∀ x ∈ Set.Icc y (y + 1),
      ENNReal.ofReal (gaussianPDFReal 0 1 (y + 1)) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, sub_zero]
    gcongr <;> nlinarith [hx.1, hx.2]
  calc ENNReal.ofReal (gaussianPDFReal 0 1 (y + 1))
      = ∫⁻ _ in Set.Icc y (y + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (y + 1)) := by
        rw [setLIntegral_const, Real.volume_Icc, show y + 1 - y = 1 by ring,
          ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ x in Set.Icc y (y + 1), gaussianPDF 0 1 x :=
        setLIntegral_mono (measurable_gaussianPDF 0 1) hmono
    _ ≤ ∫⁻ x in {x | y ≤ x}, gaussianPDF 0 1 x := lintegral_mono_set hsub

/-- Second moment: `E[X²] = v` for `X ~ N(0, v)`, as a lower Lebesgue integral. -/
theorem lintegral_sq_gaussian (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v = ENNReal.ofReal v := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun x ↦ sq_nonneg x))]
  congr 1
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

end WitsenhausenRate
