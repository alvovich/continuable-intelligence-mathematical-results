import Mathlib

set_option autoImplicit false

open Finset

namespace AliquotSmooth

/-- The sum of the proper divisors of `n`. -/
def aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- The values `φ(M)` of Euler's function at positive integers `M` all of whose prime factors are at
most `φ(M) ^ η`. -/
def smoothTotients (η : ℝ) : Set ℕ :=
  {m | ∃ M : ℕ, 0 < M ∧ Nat.totient M = m ∧ ∀ p ∈ M.primeFactors, (p : ℝ) ≤ (m : ℝ) ^ η}

open Classical in
/-- The integers whose sum of proper divisors is such a value have small upper density when `η` is
small. -/
def Statement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (#{n ∈ range N | aliquot n ∈ smoothTotients η} : ℝ) ≤ κ * N

end AliquotSmooth
