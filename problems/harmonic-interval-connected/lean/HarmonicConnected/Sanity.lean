import HarmonicConnected.Statement
import HarmonicConnected.Transfer

set_option autoImplicit false

/-!
# Satisfiability witnesses

The sets of `StatementTwo` and of `StatementConnected` (for `k = 2`) are nonempty: the pair of
intervals `[1, 1], [1, 1]` has the sum `1 + 1 = 2`, the two intervals intersect, and their union is
the interval `[1, 1]`. A fixed instance, used as a regression guard of the definitions only.
-/

namespace HarmonicConnected

/-- The pair `[1, 1], [1, 1]` as a function on `Fin 2`. -/
def onesPair : Fin 2 → ℕ+ × ℕ+ := fun _ => (1, 1)

theorem onesPair_sum :
    (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (onesPair j).1 (onesPair j).2, (nⱼ⁻¹ : ℚ)) = ((2 : ℕ+) : ℚ) := by
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat]
  simp [onesPair]
  norm_num

/-- The set of `StatementTwo` contains the pair `[1, 1], [1, 1]`. -/
theorem two_nonempty : onesPair ∈ { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty } := by
  refine ⟨fun j => ⟨le_rfl, 2, onesPair_sum⟩, 1, ?_⟩
  simp [onesPair]

/-- The set of `StatementConnected` for `k = 2` contains the pair `[1, 1], [1, 1]`. -/
theorem connected_nonempty : onesPair ∈ { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    ∃ a b : ℕ+, (⋃ j, Set.Icc (I j).1 (I j).2) = Set.Icc a b } := by
  refine ⟨fun j => ⟨le_rfl, 2, onesPair_sum⟩, 1, 1, ?_⟩
  simp [onesPair]

end HarmonicConnected
