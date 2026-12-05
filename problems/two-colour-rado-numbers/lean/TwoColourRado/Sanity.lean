import TwoColourRado.Main

set_option autoImplicit false

namespace TwoColourRado

/-- The hypothesis of `StatementSquare` is satisfiable. -/
theorem square_witness : ∃ q : ℕ, ∃ _ : 2 ≤ q, True :=
  ⟨2, le_rfl, trivial⟩

/-- The hypotheses of `StatementProduct` are satisfiable. -/
theorem product_witness : ∃ m b : ℕ, ∃ _ : 2 ≤ m, ∃ _ : m ^ 2 + m + 1 ≤ b, True :=
  ⟨2, 7, le_rfl, by norm_num, trivial⟩

/-- The smallest case of the family: `1, …, 196` has a colouring without solutions of
`x + 14 y = 98 z`. -/
theorem product_example : ¬ Forces 14 98 196 := by
  have h := (main_product 2 7 le_rfl (by norm_num)).2.1
  norm_num at h
  exact h

/-- The first values of Conjecture 6.1. -/
theorem square_example : IsRadoNumber 2 4 4 ∧ IsRadoNumber 3 9 15 := by
  have h2 := main_square 2 le_rfl
  have h3 := main_square 3 (by norm_num)
  have e : ¬ Even 3 := by decide
  rw [if_pos (by decide)] at h2
  rw [if_neg e] at h3
  norm_num at h2 h3
  exact ⟨h2, h3⟩

/-- The degenerate case: `1` is not the Rado number of `x + y = z`. -/
theorem degenerate : ¬ IsRadoNumber 1 1 1 := by
  intro h
  obtain ⟨x, hx, y, hy, z, hz, hsol, -, -⟩ := h.1 fun _ => true
  rw [Finset.mem_Icc] at hx hy hz
  omega

end TwoColourRado
