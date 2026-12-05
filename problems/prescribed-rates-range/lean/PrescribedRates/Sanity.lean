import PrescribedRates.Statement

set_option autoImplicit false

/-!
# Satisfiability of the hypotheses
-/

namespace PrescribedRates

/-- The outer hypothesis `3 ≤ h` of `Statement` is satisfiable. -/
theorem main_witness : ∃ h : ℕ, ∃ _ : 3 ≤ h, True := ⟨3, le_rfl, trivial⟩

/-- The coefficient hypothesis of `Statement` is satisfiable: all coefficients equal to `1`. -/
theorem coefficients_witness (h : ℕ) : ∃ b : Fin h → ℕ, ∀ i, 0 < b i :=
  ⟨fun _ => 1, fun _ => one_pos⟩

end PrescribedRates
