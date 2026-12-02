import WignerDilation.Support.TorusFourier
import WignerDilation.Support.CircleParseval
import Mathlib.MeasureTheory.Group.Integral

/-! # Fourier moments of actual coordinate derivatives on the unit torus -/

namespace WignerDilation.Support.TorusDifferentiation

open scoped BigOperators
open MeasureTheory UnitAddTorus AddCircle

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Translation along one genuine circle coordinate. -/
def shift (a : d) (t : UnitAddCircle) : UnitAddTorus d := Pi.single a t

omit [Fintype d] in
theorem continuous_shift (a : d) : Continuous (shift a) := by
  apply continuous_pi
  intro j
  by_cases h : j = a
  · subst j
    simp only [shift, Pi.single_eq_same]
    fun_prop
  · simpa [shift, Pi.single_apply, h] using
      (continuous_const : Continuous (fun _ : UnitAddCircle => (0 : UnitAddCircle)))

/-- The one-dimensional restriction used for integration by parts. -/
def slice (f : C(UnitAddTorus d, ℂ)) (a : d) (x : UnitAddTorus d) : C(UnitAddCircle, ℂ) :=
  ⟨fun t => f (x + shift a t), f.continuous.comp (continuous_const.add (continuous_shift a))⟩

/-- Characters respect coordinate translation exactly. -/
theorem character_shift (n : d → ℤ) (a : d) (x : UnitAddTorus d) (t : UnitAddCircle) :
    mFourier n (x + shift a t) = mFourier n x * fourier (n a) t := by
  have hadd : mFourier n (x + shift a t) = mFourier n x * mFourier n (shift a t) := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
      zsmul_add, toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  rw [hadd]
  congr 1
  change (∏ j, fourier (n j) ((Pi.single a t : UnitAddTorus d) j)) = _
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Haar invariance makes averaging a coordinate translation preserve the original integral. -/
theorem integral_shift_average (f : C(UnitAddTorus d, ℂ)) (a : d) :
    (∫ x, ∫ t, f (x + shift a t)) = ∫ x, f x := by
  rw [integral_integral_swap_of_hasCompactSupport]
  · simp_rw [integral_add_right_eq_self]
    simp
  · exact f.continuous.comp (continuous_fst.add ((continuous_shift a).comp continuous_snd))
  · exact HasCompactSupport.of_compactSpace _

/-- A Fourier coefficient is the average of genuine one-dimensional slice coefficients. -/
theorem coefficient_slice_average (f : C(UnitAddTorus d, ℂ)) (a : d) (n : d → ℤ) :
    mFourierCoeff f n = ∫ x, mFourier (-n) x * fourierCoeff (slice f a x) (n a) := by
  let h : C(UnitAddTorus d, ℂ) := mFourier (-n) * f
  have hav := integral_shift_average h a
  change (∫ x, h x) = _
  rw [← hav]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [fourierCoeff, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  change mFourier (-n) (x + shift a t) * f (x + shift a t) = _
  rw [character_shift]
  simp only [Pi.neg_apply, slice, ContinuousMap.coe_mk]
  ring

/-- Actual partial differentiation multiplies torus Fourier coefficients by 2πi n_a.
No Fourier derivative identity is assumed; it follows from circle integration by parts and Haar. -/
theorem derivative_coefficient (f g : C(UnitAddTorus d, ℂ)) (a : d)
    (hd : ∀ (x : UnitAddTorus d) (s : ℝ),
      HasDerivAt (fun t : ℝ => f (x + shift a (t : UnitAddCircle)))
        (g (x + shift a (s : UnitAddCircle))) s) (n : d → ℤ) :
    mFourierCoeff g n = (2 * Real.pi * Complex.I * (n a) : ℂ) * mFourierCoeff f n := by
  rw [coefficient_slice_average g a, coefficient_slice_average f a, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [CircleParseval.derivative_coefficient (slice f a x) (slice g a x) (hd x)]
  ring

end

end WignerDilation.Support.TorusDifferentiation
