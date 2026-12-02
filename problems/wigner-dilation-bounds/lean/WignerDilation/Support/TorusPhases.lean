import WignerDilation.Support.TorusDifferentiation

/-! # Smooth finite Fourier phases and their actual coordinate derivatives -/

namespace WignerDilation.Support.TorusPhases

open scoped BigOperators ContDiff
open UnitAddTorus AddCircle

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- Fourier phases have unit modulus pointwise on the torus. -/
theorem character_unit (n : d → ℤ) (x : UnitAddTorus d) :
    star (mFourier n x) * mFourier n x = 1 := by
  rw [RCLike.star_def, ← mFourier_neg, ← mFourier_add]
  simp only [neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]

omit [DecidableEq d] in
/-- A torus phase lifted to real coordinates is genuinely smooth in all variables. -/
theorem smooth (n : d → ℤ) :
    ContDiff ℝ ∞ (fun t : d → ℝ => mFourier n (fun a => (t a : UnitAddCircle))) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  have h (a : d) : ContDiff ℝ ∞ (fun t : d → ℝ => (t a : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  fun_prop

/-- Actual differentiation in one coordinate gives its integral frequency. -/
theorem hasDerivAt_phase (n : d → ℤ) (a : d) (x : UnitAddTorus d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => mFourier n (x + TorusDifferentiation.shift a (t : UnitAddCircle)))
      ((2 * Real.pi * Complex.I * (n a) : ℂ) *
        mFourier n (x + TorusDifferentiation.shift a (s : UnitAddCircle))) s := by
  simp only [TorusDifferentiation.character_shift]
  have h := (hasDerivAt_fourier 1 (n a) s).const_mul (mFourier n x)
  have he : mFourier n x * (2 * Real.pi * Complex.I * (n a) / (1 : ℂ) *
      fourier (n a) (s : UnitAddCircle)) =
      (2 * Real.pi * Complex.I * (n a) : ℂ) *
        (mFourier n x * fourier (n a) (s : UnitAddCircle)) := by ring
  rw [← he]
  simpa only [Complex.ofReal_one] using h

end

end WignerDilation.Support.TorusPhases
