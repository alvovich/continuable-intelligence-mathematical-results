import Mathlib

set_option autoImplicit false

namespace TwoColourRado

/-- Every colouring of `1, …, N` with two colours has a solution of `x + a y = c z` in one
colour. -/
def Forces (a c N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ x ∈ Finset.Icc 1 N, ∃ y ∈ Finset.Icc 1 N, ∃ z ∈ Finset.Icc 1 N,
    x + a * y = c * z ∧ χ x = χ y ∧ χ y = χ z

/-- `R` is the two-colour Rado number of `x + a y = c z`. -/
def IsRadoNumber (a c R : ℕ) : Prop := IsLeast {N | Forces a c N} R

/-- Conjecture 6.1 of Gasarch, Moriarty and Tumma: the Rado number of `x + q y = q² z` is `q³ / 2`
for even `q` and `(q³ + q) / 2` for odd `q`. -/
def StatementSquare : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    IsRadoNumber q (q ^ 2) (if Even q then q ^ 3 / 2 else (q ^ 3 + q) / 2)

/-- Conjecture 3.7 of the same paper, that the Rado number of `x + a y = a b z` is `a²` for
`a ≥ 2 b - 1`, is false, for infinitely many pairs: `a = m b` with `m ≥ 2` and `b ≥ m² + m + 1`
satisfies `a ≥ 2 b - 1`, and `1, …, a²` has a colouring without solutions in one colour. -/
def StatementProduct : Prop :=
  ∀ m b : ℕ, 2 ≤ m → m ^ 2 + m + 1 ≤ b →
    2 * b - 1 ≤ m * b ∧ ¬ Forces (m * b) (m * b * b) ((m * b) ^ 2) ∧
      ¬ IsRadoNumber (m * b) (m * b * b) ((m * b) ^ 2)

end TwoColourRado
