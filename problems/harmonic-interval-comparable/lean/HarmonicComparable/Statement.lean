import Mathlib

set_option autoImplicit false

/-!
# Erdős Problem 288: pairs of intervals with comparable right ends

The set below is the set of the formal-conjectures statement `erdos_288` (file
`FormalConjectures/ErdosProblems/288.lean`), written with the same conventions: an interval is a
pair `(lower end, upper end)` in `ℕ+ × ℕ+`, the sum over an interval is written over `Set.Icc` of
`ℕ+`, and the integral value is `∃ n : ℕ+`. It carries one added condition, joined by `∧` after the
original clause (the original clause is put in parentheses so that the added condition does not
fall under its `∀ j` and `∃ n`): the larger right end is at most the `K`-th power of the smaller
right end. The statement asserts finiteness for every `K`.

Degenerate cases.
* `K = 0`: the condition reads `max ≤ 1`, so both right ends are `1`; with `1 ≤ (I j).1 ≤ (I j).2`
  both intervals are `[1, 1]`, and the set has at most one element (`[1, 1], [1, 1]`, sum `2`).
* `K = 1`: the condition reads `max ≤ min`, so both right ends are equal; the two intervals share
  their right end and intersect.
* Intersecting pairs satisfy the added condition for some `K` only when their right ends are
  comparable in this sense; the statement says nothing more about them than the original clause and
  the added condition.
* An empty interval (`(I j).1 > (I j).2`) is excluded by the clause `(I j).1 ≤ (I j).2`, as in the
  source.
-/

namespace HarmonicComparable

/-- For every `K`, the pairs of intervals of the set of `erdos_288` whose larger right end is at
most the `K`-th power of the smaller right end form a finite set. -/
def Statement : Prop :=
  ∀ K : ℕ, Set.Finite { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    max (I 0).2 (I 1).2 ≤ (min (I 0).2 (I 1).2) ^ K }

end HarmonicComparable
