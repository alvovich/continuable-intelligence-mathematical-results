import CoprimeDensity.Statement

/-!
# The hypotheses

The hypotheses of the statements can be satisfied.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- A set of moduli with two prime divisors. -/
theorem witness_seven : ∃ (M : Finset ℕ) (_r : ℕ → ℕ), ∃ (_ : ∀ m ∈ M, 1 < m)
    (_ : #(M.lcm id).primeFactors ≤ 7), True := by
  refine ⟨{2, 3}, fun _ => 0, by simp, ?_, trivial⟩
  have h : (({2, 3} : Finset ℕ).lcm id) = 2 * 3 := rfl
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num)]
  refine (card_union_le _ _).trans ?_
  rw [Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
  simp

/-- `StatementEight` has no hypotheses. -/
theorem witness_eight : True := trivial

/-- `StatementCovering` is about all rational numbers. -/
theorem witness_covering : ∃ _c : ℚ, True := ⟨0, trivial⟩

end CoprimeDensity
