import HarmonicCubicFour.Three

set_option autoImplicit false

/-!
# The value of a normal form on a meridian
-/

namespace HarmonicCubicFour

open Real

/-- The value of a normal form at a point of the meridian of angle `φ`. -/
theorem value_on_meridian (b κ c β φ x s : ℝ) :
    x ^ 3 - 3 / 2 * x * ((s * cos φ) ^ 2 + (s * sin φ) ^ 2) -
        3 * b * x * (cos κ * ((s * cos φ) ^ 2 - (s * sin φ) ^ 2) +
          2 * sin κ * ((s * cos φ) * (s * sin φ))) +
        c * (cos β * ((s * cos φ) ^ 3 - 3 * (s * cos φ) * (s * sin φ) ^ 2) +
          sin β * (3 * (s * cos φ) ^ 2 * (s * sin φ) - (s * sin φ) ^ 3)) =
      x ^ 3 - 3 * (1 / 2 + b * cos (2 * φ - κ)) * x * s ^ 2 + c * cos (3 * φ - β) * s ^ 3 := by
  have hcs := sin_sq_add_cos_sq φ
  rw [cos_sub, cos_sub, cos_two_mul, sin_two_mul, cos_three_mul, sin_three_mul]
  linear_combination (-(3 / 2) * x * s ^ 2 + 3 * x * s ^ 2 * (b * cos κ) -
    3 * cos φ * s ^ 3 * (c * cos β) + 3 * sin φ * s ^ 3 * (c * sin β)) * hcs

end HarmonicCubicFour
