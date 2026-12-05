import HarmonicCubicFour.Statement

set_option autoImplicit false

/-!
# The normal form at the Lawson cubic

A cubic form on `ℝ⁴ = ℂ²` in the coordinates with `2 |z|² + |o|² = 3 |x|²`: the Lawson cubic with
the coefficient `w` and five complex coefficients.
-/

namespace HarmonicCubicFour

open ComplexConjugate

/-- The cubic form with the coefficient `w` of the Lawson cubic and the coefficients `c k`. -/
noncomputable def cub (w : ℝ) (c : ℕ → ℂ) (z o : ℂ) : ℝ :=
  w * (z ^ 2 * o).re + (c 2 * (((4 * Complex.normSq z - Complex.normSq o) / 3 : ℝ) * conj o) +
    c 3 * ((6 / 7 : ℝ) * ((2 / 3 : ℝ) * z ^ 3 + (1 / 2 : ℝ) * (conj z * conj o ^ 2))) +
    c 4 * (z ^ 2 * conj o) + c 5 * (z * conj o ^ 2) + c 6 * conj o ^ 3).re

/-- The square of the norm of the form, `32` times the mean of its square on the sphere. -/
noncomputable def vform (w : ℝ) (c : ℕ → ℂ) : ℝ :=
  9 * w ^ 2 + 12 * Complex.normSq (c 2) + 54 / 7 * Complex.normSq (c 3) +
    9 * Complex.normSq (c 4) + 18 * Complex.normSq (c 5) + 108 * Complex.normSq (c 6)

/-- Eight points of the circle of maximum points of the Lawson cubic. -/
noncomputable def pt (j : ℕ) : ℂ × ℂ :=
  (Complex.exp ((Real.pi * j / 4 : ℝ) * Complex.I), Complex.exp ((-(Real.pi * j / 2) : ℝ) *
    Complex.I))

/-- The mean of a function over the eight points. -/
noncomputable def ov (F : ℂ × ℂ → ℝ) : ℝ := (∑ j ∈ Finset.range 8, F (pt j)) / 8

/-- A real-linear map that preserves the quadratic form `2 |z|² + |o|²`. -/
def Isom (f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) : Prop :=
  ∀ v, 2 * Complex.normSq (f v).1 + Complex.normSq (f v).2 =
    2 * Complex.normSq v.1 + Complex.normSq v.2

/-- The form is at most one on the sphere, and its mean over the images of the circle under all
isometries is at most `w`. -/
structure Model (w : ℝ) (c : ℕ → ℂ) : Prop where
  le_one : ∀ z o : ℂ, 2 * Complex.normSq z + Complex.normSq o = 3 → cub w c z o ≤ 1
  ov_le : ∀ f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ, Isom f → ov (fun v => cub w c (f v).1 (f v).2) ≤ w

end HarmonicCubicFour
