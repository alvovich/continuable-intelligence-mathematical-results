import Mathlib

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- The sum of the reciprocals of the products of `k` pairwise coprime elements of `M`. -/
def coprimeSum (M : Finset ℕ) (k : ℕ) : ℚ :=
  ∑ s ∈ M.powersetCard k with ∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → m.Coprime m', ∏ m ∈ s, (1 / m : ℚ)

/-- The bound `∑ 1/m - ∑ 1/(m m') + ∑ 1/(m m' m'')`, where the second sum is over the pairs of
coprime elements of `M` and the third one over the triples of pairwise coprime elements. -/
def bound (M : Finset ℕ) : ℚ := ∑ m ∈ M, (1 / m : ℚ) - coprimeSum M 2 + coprimeSum M 3

/-- The density of the integers in at least one of the classes `r m` modulo `m`, `m ∈ M`. -/
def density (M : Finset ℕ) (r : ℕ → ℕ) : ℚ :=
  (#{x ∈ range (M.lcm id) | ∃ m ∈ M, x ≡ r m [MOD m]} : ℚ) / M.lcm id

/-- The bound holds if the moduli have at most seven prime divisors in all. -/
def StatementSeven : Prop :=
  ∀ (M : Finset ℕ) (r : ℕ → ℕ), (∀ m ∈ M, 1 < m) → #(M.lcm id).primeFactors ≤ 7 →
    density M r ≤ bound M

/-- Seven cannot be replaced by eight. -/
def StatementEight : Prop :=
  ∃ (M : Finset ℕ) (r : ℕ → ℕ), (∀ m ∈ M, 1 < m) ∧
    (M.lcm id).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19} ∧ bound M < density M r

/-- The bound takes arbitrarily small values for systems that cover all integers. -/
def StatementCovering : Prop :=
  ∀ c : ℚ, ∃ (M : Finset ℕ) (r : ℕ → ℕ), (∀ m ∈ M, 1 < m) ∧ density M r = 1 ∧ bound M < c

end CoprimeDensity
