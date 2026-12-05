import Mathlib

/-!
# The formula printed for the constant of the sector for `2 × 2` matrices

It lies below `2 ^ (1 - 2α/π)`.

Remark 5.16 of arXiv:2611.01503v2 quotes, for `0 < α < π/4`, the constant of the sector
`{|arg z| ≤ α}` for `2 × 2` matrices (Crouzeix 2004, Theorem 4.2) as the supremum over `y > 0` of
the function `phi α y` below.
-/

set_option autoImplicit false

namespace SectorTwo

open Real

/-- The function printed in Remark 5.16 of arXiv:2611.01503v2; its supremum over `y > 0` is quoted
there as the constant of the sector for `2 × 2` matrices. -/
noncomputable def phi (α y : ℝ) : ℝ :=
  tanh (π * y / 4) * ((sin α + √(sin α ^ 2 + sinh (α * y) ^ 2)) / sinh (α * y))

/-- An explicit upper bound. -/
noncomputable def bound (α : ℝ) : ℝ := √(3 / (1 + 8 * α ^ 2 / π ^ 2))

/-- For `0 < α < π/4` the supremum of `phi α` over `y > 0` is at most `bound α`, and it is smaller
than `2 ^ (1 - 2α/π)`. -/
def Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < π / 4 →
    (∀ y : ℝ, 0 < y → phi α y ≤ bound α) ∧ bound α < (2 : ℝ) ^ (1 - 2 * α / π) ∧
      BddAbove (phi α '' Set.Ioi 0) ∧
        sSup (phi α '' Set.Ioi 0) < (2 : ℝ) ^ (1 - 2 * α / π)

end SectorTwo
