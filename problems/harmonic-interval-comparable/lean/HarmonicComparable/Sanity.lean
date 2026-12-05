import HarmonicComparable.Statement
import HarmonicComparable.Transfer

set_option autoImplicit false

/-!
# Satisfiability witness

For every `K` the set of `Statement` is nonempty: the pair of intervals `[1, 1], [1, 1]` has the
sum `1 + 1 = 2`, and `max 1 1 = 1 ≤ 1 ^ K = min 1 1 ^ K`. A fixed instance, used as a regression
guard of the definition only.
-/

namespace HarmonicComparable

/-- The pair `[1, 1], [1, 1]` as a function on `Fin 2`. -/
def onesPair : Fin 2 → ℕ+ × ℕ+ := fun _ => (1, 1)

theorem onesPair_sum :
    (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (onesPair j).1 (onesPair j).2, (nⱼ⁻¹ : ℚ)) = ((2 : ℕ+) : ℚ) := by
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat]
  simp [onesPair]
  norm_num

/-- For every `K` the set of `Statement` contains the pair `[1, 1], [1, 1]`. -/
theorem comparable_nonempty (K : ℕ) : onesPair ∈ { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    max (I 0).2 (I 1).2 ≤ (min (I 0).2 (I 1).2) ^ K } := by
  refine ⟨fun j => ⟨le_rfl, 2, onesPair_sum⟩, ?_⟩
  simp [onesPair]

end HarmonicComparable
