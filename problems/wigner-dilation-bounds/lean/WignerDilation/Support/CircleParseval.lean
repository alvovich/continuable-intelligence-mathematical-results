import WignerDilation.Support.CircleDifferentiation
import WignerDilation.Support.SpectralGap

/-! # Parseval and the first two moments of a differentiable periodic scalar function -/

namespace WignerDilation.Support.CircleParseval

open scoped ComplexConjugate
open MeasureTheory AddCircle

/-- Passing to the unit circle preserves the normalized interval coefficients. -/
theorem coefficient_lift (f : UnitAddCircle → ℂ) (n : ℤ) :
    fourierCoeff f n = fourierCoeffOn zero_lt_one (fun s : ℝ => f s) n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
  simp

/-- The coefficient identity applies to continuous circle functions with an actual derivative
of their periodic lift, rather than to an assumed Fourier multiplier. -/
theorem derivative_coefficient (f g : C(UnitAddCircle, ℂ))
    (hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f t) (g s) s) (n : ℤ) :
    fourierCoeff g n = (2 * Real.pi * Complex.I * n) * fourierCoeff f n := by
  rw [coefficient_lift, coefficient_lift]
  apply CircleDifferentiation.coefficient_derivative (fun s _ => hd s)
  · exact ((map_continuous g).comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
  · have h : ((1 : ℝ) : UnitAddCircle) = 0 := by
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, by simp⟩
    change f ((1 : ℝ) : UnitAddCircle) = f 0
    rw [h]

/-- The cross Parseval identity on the circle. -/
theorem hasSum_product (f g : C(UnitAddCircle, ℂ)) :
    HasSum (fun n => conj (fourierCoeff f n) * fourierCoeff g n)
      (∫ x, conj (f x) * g x ∂haarAddCircle) := by
  let f₂ := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f
  let g₂ := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ g
  have h : HasSum (fun n => conj (fourierCoeff f₂ n) * fourierCoeff g₂ n)
      (∫ x, conj (f₂ x) * g₂ x ∂haarAddCircle) := by
    simp_rw [mul_comm (conj _)]
    refine HasSum.congr_fun (fourierBasis.hasSum_inner_mul_inner f₂ g₂) (fun n => ?_)
    simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_conj_symm,
      mul_comm (inner ℂ f₂ _)]
  simp only [f₂, g₂, fourierCoeff_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle f,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle g] with x hf hg
  rw [hf, hg]

/-- The actual continuous function is determined by its Fourier coefficients. -/
theorem coefficient_ext (f g : C(UnitAddCircle, ℂ))
    (h : ∀ n, fourierCoeff f n = fourierCoeff g n) : f = g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) haarAddCircle
  apply fourierBasis.repr.injective
  ext n
  simpa only [fourierBasis_repr, fourierCoeff_toLp] using h n

/-- Real Parseval for squared norms of continuous circle functions. -/
theorem hasSum_norm_sq (f : C(UnitAddCircle, ℂ)) :
    HasSum (fun n => ‖fourierCoeff f n‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp only [fourierCoeff_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle f] with x hx
  rw [hx]

/-- The integer spectral inequality, with its exact equality support, for the actual
Fourier coefficients of continuous functions. -/
theorem spectral_inequality (f h : C(UnitAddCircle, ℂ))
    (hc : ∀ n, fourierCoeff h n = (n : ℂ) * fourierCoeff f n) :
    (∫ x, (conj (f x) * h x).re ∂haarAddCircle) ≤
      (∫ x, ‖h x‖ ^ 2 ∂haarAddCircle) ∧
    ((∫ x, ‖h x‖ ^ 2 ∂haarAddCircle) =
      (∫ x, (conj (f x) * h x).re ∂haarAddCircle) ↔
      ∀ n, n ≠ 0 → n ≠ 1 → fourierCoeff f n = 0) := by
  have hp : HasSum (fun (n : ℤ) => (n : ℝ) * ‖fourierCoeff f n‖ ^ 2)
      (∫ x, (conj (f x) * h x).re ∂haarAddCircle) := by
    have hs := RCLike.hasSum_re ℂ (hasSum_product f h)
    change HasSum (fun n => (conj (fourierCoeff f n) * fourierCoeff h n).re)
      ((∫ x, conj (f x) * h x ∂haarAddCircle).re) at hs
    have hi : Integrable (fun x => conj (f x) * h x) haarAddCircle :=
      ((map_continuous f).star.mul (map_continuous h)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq : (∫ x, conj (f x) * h x ∂haarAddCircle).re =
        ∫ x, (conj (f x) * h x).re ∂haarAddCircle :=
      (Complex.reCLM.integral_comp_comm hi).symm
    rw [heq] at hs
    refine hs.congr_fun fun n => ?_
    rw [hc, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.normSq_eq_norm_sq]
  have he : HasSum (fun (n : ℤ) => (n : ℝ) ^ 2 * ‖fourierCoeff f n‖ ^ 2)
      (∫ x, ‖h x‖ ^ 2 ∂haarAddCircle) := by
    convert hasSum_norm_sq h using 1
    ext n
    rw [hc, norm_mul, mul_pow]
    simp
  have hh := SpectralGap.moment_gap (fun n => ‖fourierCoeff f n‖ ^ 2)
    (fun _ => sq_nonneg _) hp he
  simpa only [sq_eq_zero_iff, norm_eq_zero] using hh

/-- The canonical two-frequency circle polynomial. -/
noncomputable def twoMode (a b : ℂ) : C(UnitAddCircle, ℂ) :=
  a • fourier 0 + b • fourier 1

/-- Its Fourier support is exactly the prescribed two coefficients. -/
theorem twoMode_coefficient (a b : ℂ) (n : ℤ) :
    fourierCoeff (twoMode a b) n =
      (if n = 0 then a else 0) + (if n = 1 then b else 0) := by
  change fourierCoeff (a • (⇑(fourier 0)) + b • (⇑(fourier 1))) n = _
  rw [fourierCoeff.add]
  · simp only [Pi.add_apply, fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul]
    simp [Pi.single_apply, mul_ite]
  · exact ((map_continuous (fourier 0)).const_smul a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((map_continuous (fourier 1)).const_smul b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Vanishing of all nonbinary coefficients is an equality of the original functions. -/
theorem binary_support_iff (f : C(UnitAddCircle, ℂ)) :
    (∀ n, n ≠ 0 → n ≠ 1 → fourierCoeff f n = 0) ↔
      f = twoMode (fourierCoeff f 0) (fourierCoeff f 1) := by
  constructor
  · intro h
    apply coefficient_ext
    intro n
    rw [twoMode_coefficient]
    by_cases h₀ : n = 0
    · simp [h₀]
    by_cases h₁ : n = 1
    · simp [h₁]
    simp [h₀, h₁, h n h₀ h₁]
  · intro h n h₀ h₁
    rw [h, twoMode_coefficient]
    simp [h₀, h₁]

/-- The normalized derivative is defined from the real derivative, not independently. -/
noncomputable def normalizedDerivative (g : C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • g

/-- The normalized actual derivative has the integer frequency as multiplier. -/
theorem normalizedDerivative_coefficient (f g : C(UnitAddCircle, ℂ))
    (hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f t) (g s) s) (n : ℤ) :
    fourierCoeff (normalizedDerivative g) n = (n : ℂ) * fourierCoeff f n := by
  change fourierCoeff ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (⇑g)) n = _
  rw [fourierCoeff.const_smul, derivative_coefficient f g hd]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((2 * Real.pi * Complex.I * n) * fourierCoeff f n) = _
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

/-- The sharp circle inequality and equality case for an actual continuously differentiable
periodic function. This supplies the analytic input of the closed-frame energy theorem. -/
theorem periodic_energy_and_equality (f g : C(UnitAddCircle, ℂ))
    (hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f t) (g s) s) :
    (∫ x, (conj (f x) * normalizedDerivative g x).re ∂haarAddCircle) ≤
      (∫ x, ‖normalizedDerivative g x‖ ^ 2 ∂haarAddCircle) ∧
    ((∫ x, ‖normalizedDerivative g x‖ ^ 2 ∂haarAddCircle) =
      (∫ x, (conj (f x) * normalizedDerivative g x).re ∂haarAddCircle) ↔
      f = twoMode (fourierCoeff f 0) (fourierCoeff f 1)) := by
  have h := spectral_inequality f (normalizedDerivative g)
    (normalizedDerivative_coefficient f g hd)
  exact ⟨h.1, h.2.trans (binary_support_iff f)⟩

end WignerDilation.Support.CircleParseval
