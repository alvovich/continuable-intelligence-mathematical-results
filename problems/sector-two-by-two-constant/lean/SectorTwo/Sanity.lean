import SectorTwo.Main

/-! # Boundary behaviour of the two constants -/

set_option autoImplicit false

namespace SectorTwo

open Real

/-- The hypotheses are satisfiable. -/
theorem statement_witness : ∃ (α : ℝ) (_ : 0 < α) (_ : α < π / 4) (y : ℝ) (_ : 0 < y), True :=
  ⟨π / 8, by positivity, by linarith [pi_pos], 1, one_pos, trivial⟩

/-- At `α = π/4` the two bounds coincide: both are `√2`. -/
theorem bound_at_quarter : bound (π / 4) = √2 ∧ (2 : ℝ) ^ (1 - 2 * (π / 4) / π) = √2 := by
  have hπ := pi_ne_zero
  constructor
  · rw [bound, show 3 / (1 + 8 * (π / 4) ^ 2 / π ^ 2) = 2 by field_simp; norm_num]
  · rw [show 1 - 2 * (π / 4) / π = 1 / 2 by field_simp; norm_num, sqrt_eq_rpow]

/-- The function is positive on the whole range, so the supremum is not degenerate. -/
theorem phi_pos {α y : ℝ} (h0 : 0 < α) (h1 : α < π / 4) (hy : 0 < y) : 0 < phi α y := by
  have hπ := pi_pos
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht : 0 < tanh (π * y / 4) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (by positivity)) (cosh_pos _)
  have hS : 0 < sinh (α * y) := sinh_pos_iff.2 (by positivity)
  have hr : 0 ≤ √(sin α ^ 2 + sinh (α * y) ^ 2) := sqrt_nonneg _
  exact mul_pos ht (div_pos (by linarith) hS)

end SectorTwo
