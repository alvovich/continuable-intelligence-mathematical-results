import Mathlib

set_option autoImplicit false

/-!
# Erdős Problem 288: intervals whose union is an interval

The sets below are the sets of the formal-conjectures statements `erdos_288` and
`erdos_288.variants.k_intervals` (file `FormalConjectures/ErdosProblems/288.lean`), written with the
same conventions: an interval is a pair `(lower end, upper end)` in `ℕ+ × ℕ+`, the sum over an
interval is written over `Set.Icc` of `ℕ+`, and the integral value is `∃ n : ℕ+`. Each set carries
one added condition, joined by `∧` after the original clause (the original clause is put in
parentheses so that the added condition does not fall under its `∀ j` and `∃ n`):

* `StatementTwo`: the two intervals `I 0` and `I 1` intersect;
* `StatementConnected`: the union of the `k` intervals is an interval `Set.Icc a b` of `ℕ+`.

Degenerate cases.
* `k = 0` in `StatementConnected`: the clause `∀ j` is vacuous, the union is empty and equals
  `Set.Icc 2 1`; the set is the whole of `Fin 0 → ℕ+ × ℕ+`, which has one element.
* `k = 1`: the union is the single interval, so the added condition always holds; the set is the
  `k = 1` set of `erdos_288.variants.k_intervals`.
* An empty interval (`(I j).1 > (I j).2`) is excluded by the clause `(I j).1 ≤ (I j).2`, as in the
  source; for `k ≥ 1` the union `Set.Icc a b` is then nonempty, so `a ≤ b`.
* In `StatementTwo` the intersection condition is the case `k = 2` of the union condition in which
  the two intervals share a point; the case of two adjacent disjoint intervals (`(I 0).2 + 1 =
  (I 1).1`) belongs to `StatementConnected` only.
-/

namespace HarmonicConnected

/-- The pairs of intervals of the set of `erdos_288` which intersect form a finite set. -/
def StatementTwo : Prop :=
  Set.Finite { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty }

/-- For every `k`, the `k`-tuples of intervals of the set of `erdos_288.variants.k_intervals`
whose union is an interval form a finite set. -/
def StatementConnected : Prop :=
  ∀ k, Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    ∃ a b : ℕ+, (⋃ j, Set.Icc (I j).1 (I j).2) = Set.Icc a b }

/-- Both statements. -/
def Statement : Prop :=
  StatementTwo ∧ StatementConnected

end HarmonicConnected
