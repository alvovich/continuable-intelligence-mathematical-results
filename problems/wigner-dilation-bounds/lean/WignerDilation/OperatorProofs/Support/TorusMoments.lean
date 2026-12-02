import WignerDilation.Support.TorusDifferentiation
import WignerDilation.Support.PositiveMoments

open WignerDilation.Support

/-! # Actual torus frame derivatives, positive moments, and exact binary spectral support -/

namespace WignerDilation.OperatorProofs.Support.TorusMoments

open scoped BigOperators ComplexOrder
open MeasureTheory Matrix UnitAddTorus TorusFourier

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d N Q : Type*} [Fintype d] [DecidableEq d]

/-- Entries of a continuous matrix-valued torus map. -/
abbrev Curve (d N Q : Type*) := N → Q → C(UnitAddTorus d, ℂ)

/-- The actual derivative along the a-th coordinate circle, at every base point. -/
def IsDerivative (X G : Curve d N Q) (a : d) : Prop :=
  ∀ r i (x : UnitAddTorus d) (s : ℝ),
    HasDerivAt (fun t : ℝ => X r i (x + TorusDifferentiation.shift a (t : UnitAddCircle)))
      (G r i (x + TorusDifferentiation.shift a (s : UnitAddCircle))) s

/-- Normalization by the fixed angular frequency of the unit circle. -/
def normalizedDerivative (G : Curve d N Q) : Curve d N Q :=
  fun r i => (2 * Real.pi * Complex.I : ℂ)⁻¹ • G r i

omit [DecidableEq d] in
/-- Fourier coefficients commute with scalar multiplication in the actual integral. -/
theorem coefficient_smul (c : ℂ) (f : C(UnitAddTorus d, ℂ)) (n : d → ℤ) :
    mFourierCoeff (c • f) n = c * mFourierCoeff f n := by
  simp only [mFourierCoeff, ContinuousMap.smul_apply, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- Genuine coordinate differentiation gives the matrix frequency multiplier. -/
theorem derivative_coefficient (X G : Curve d N Q) (a : d) (hd : IsDerivative X G a)
    (n : d → ℤ) : coefficient (normalizedDerivative G) n = (n a : ℝ) • coefficient X n := by
  ext r i
  change mFourierCoeff ((2 * Real.pi * Complex.I : ℂ)⁻¹ • G r i) n =
    (n a : ℝ) • mFourierCoeff (X r i) n
  rw [coefficient_smul, TorusDifferentiation.derivative_coefficient (X r i) (G r i) a (hd r i)]
  have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [Complex.real_smul]
  push_cast
  field_simp

variable [Fintype N]

/-- The connection integral is the first moment of the actual Fourier Gram weights. -/
theorem hasSum_first_moment (X G : Curve d N Q) (a : d) (hd : IsDerivative X G a) :
    HasSum (fun n : d → ℤ => (n a : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (integratedGram X (normalizedDerivative G)) := by
  refine (hasSum_gram X (normalizedDerivative G)).congr_fun fun n => ?_
  rw [derivative_coefficient X G a hd n, Matrix.mul_smul]

/-- The derivative Gram integral is the second moment. -/
theorem hasSum_second_moment (X G : Curve d N Q) (a : d) (hd : IsDerivative X G a) :
    HasSum (fun n : d → ℤ => ((n a : ℝ) ^ 2) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (integratedGram (normalizedDerivative G) (normalizedDerivative G)) := by
  refine (hasSum_gram (normalizedDerivative G) (normalizedDerivative G)).congr_fun fun n => ?_
  rw [derivative_coefficient X G a hd n, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [star_trivial, pow_two]

omit [DecidableEq d] in
/-- Constant pointwise connections yield their exact matrix integral. -/
theorem integratedGram_eq (X Y : Curve d N Q) (P : Matrix Q Q ℂ)
    (h : ∀ x, (value X x).conjTranspose * value Y x = P) : integratedGram X Y = P := by
  ext i j
  change (∫ x, ∑ r, star (X r i x) * Y r j x) = P i j
  have he (x : UnitAddTorus d) : (∑ r, star (X r i x) * Y r j x) = P i j := by
    simpa [value, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (h x) i) j
  simp_rw [he]
  simp

/-- The total excess is an unconditional sum of positive integer-lattice costs. -/
theorem hasSum_excess (X : Curve d N Q) (G : d → Curve d N Q)
    (hd : ∀ a, IsDerivative X (G a) a) :
    HasSum (fun n : d → ℤ => (LatticeCost.totalCost n : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (∑ a, (integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) -
        integratedGram X (normalizedDerivative (G a)))) := by
  have hs (a : d) : HasSum (fun n : d → ℤ => (LatticeCost.cost (n a) : ℝ) •
      ((coefficient X n).conjTranspose * coefficient X n))
      (integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) -
        integratedGram X (normalizedDerivative (G a))) := by
    refine ((hasSum_second_moment X (G a) a (hd a)).sub
      (hasSum_first_moment X (G a) a (hd a))).congr_fun fun n => ?_
    rw [← sub_smul]
    congr 1
    simp only [LatticeCost.cost, Int.cast_mul, Int.cast_sub, Int.cast_one]
    ring
  refine (hasSum_sum (fun a (_ : a ∈ Finset.univ) => hs a)).congr_fun fun n => ?_
  simp only [LatticeCost.totalCost, Int.cast_sum, Finset.sum_smul]

/-- Zero total excess is exactly binary support of the true Fourier weights. -/
theorem excess_zero_iff [Finite Q] (X : Curve d N Q) (G : d → Curve d N Q)
    (hd : ∀ a, IsDerivative X (G a) a) :
    (∑ a, (integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) -
      integratedGram X (normalizedDerivative (G a)))) = 0 ↔
      ∀ n : d → ℤ, (∃ a, n a ≠ 0 ∧ n a ≠ 1) → coefficient X n = 0 := by
  rw [PositiveMoments.positive_cost_zero_iff _
    (fun n => by exact_mod_cast LatticeCost.totalCost_nonneg n) _
    (fun _ => Matrix.posSemidef_conjTranspose_mul_self _) (hasSum_excess X G hd)]
  constructor
  · intro h n hn
    have hc : (LatticeCost.totalCost n : ℝ) ≠ 0 := by
      have ht := LatticeCost.two_le_totalCost n hn
      exact_mod_cast (show LatticeCost.totalCost n ≠ 0 by omega)
    have hz := h n hc
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hz
  · intro h n hn
    have hc : LatticeCost.totalCost n ≠ 0 := by exact_mod_cast hn
    have hb : ¬ ∀ a, n a = 0 ∨ n a = 1 := by
      intro hb
      exact hc ((LatticeCost.totalCost_eq_zero_iff n).mpr hb)
    push Not at hb
    rw [h n hb]
    simp

end

end WignerDilation.OperatorProofs.Support.TorusMoments
