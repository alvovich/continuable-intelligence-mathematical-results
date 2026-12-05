import TotientOmega.Statement

/-!
# Regression guards for the definitions of the statement

Fixed small instances: they guard the definitions against an accidental change and are not
evidence for any claim.

* `totient_zero_one`: `φ 0 = 0 ≠ 1 = φ 1`, so `0` is not a solution.
* `solution_one`, `solution_three`, `solution_fifteen`: the solutions `1`, `3`, `15` named in the
  docstring of `Statement`, with their values of `ω n + ω (n + 1)`.
* `main_witness`: the satisfiability formula the gate derives for `main`: the hypothesis
  `φ n = φ (n + 1)` of `Statement` has the model `n = 1`.
-/

set_option autoImplicit false

open scoped Nat ArithmeticFunction.omega

namespace TotientOmega

theorem totient_zero_one : φ 0 = 0 ∧ φ 1 = 1 := by decide

theorem solution_one : φ 1 = φ (1 + 1) ∧ ω 1 + ω (1 + 1) = 1 := by
  refine ⟨by decide, ?_⟩
  simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.reduceAdd,
    Nat.primeFactorsList_ofNat, Nat.primeFactorsList_one]
  decide

theorem solution_three : φ 3 = φ (3 + 1) ∧ ω 3 + ω (3 + 1) = 2 := by
  refine ⟨by decide, ?_⟩
  simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.reduceAdd,
    Nat.primeFactorsList_ofNat]
  decide

theorem solution_fifteen : φ 15 = φ (15 + 1) ∧ ω 15 + ω (15 + 1) = 3 := by
  refine ⟨by decide, ?_⟩
  simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.reduceAdd,
    Nat.primeFactorsList_ofNat]
  decide

/-- The satisfiability formula of `main : Statement`: `n = 1` is a solution. -/
theorem main_witness : ∃ n : ℕ, ∃ _ : φ n = φ (n + 1), True :=
  ⟨1, solution_one.1, trivial⟩

end TotientOmega
