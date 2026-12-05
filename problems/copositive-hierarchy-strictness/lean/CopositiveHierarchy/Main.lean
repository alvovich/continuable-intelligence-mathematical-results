import CopositiveHierarchy.Orbit
import CopositiveHierarchy.Duplication

/-!
# Strictness for every size at least five
-/

set_option autoImplicit false

namespace CopositiveHierarchy

/-- All inclusions are strict, `r = 0` included. -/
theorem ssubset_all {n : ℕ} (hn : 5 ≤ n) (r : ℕ) : parrilo n r ⊂ parrilo n (r + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact (ssubset_iff _ _).2 (main_strict r)
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ssubset_succ ih

/-- The answer to the question for all sizes. -/
theorem main_all : StatementAll := fun _ hn r _ => ssubset_all hn r

/-- The side condition of `main_orbit` is satisfiable. -/
theorem main_orbit_witness : ∃ s : ℕ, ∃ _ : 1 ≤ s, True := ⟨1, le_rfl, trivial⟩

/-- The side conditions of `main_all` are satisfiable. -/
theorem main_all_witness : ∃ n : ℕ, ∃ _ : 5 ≤ n, ∃ r : ℕ, ∃ _ : 1 ≤ r, True :=
  ⟨5, le_rfl, 1, le_rfl, trivial⟩

end CopositiveHierarchy
