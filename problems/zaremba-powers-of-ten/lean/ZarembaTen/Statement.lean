import Mathlib

set_option autoImplicit false

namespace ZarembaTen

/-- The partial quotients of `a / q = [0; x₁, x₂, ...]` for `0 ≤ a < q`, by the Euclidean
algorithm. The last one is at least two if `0 < a < q`. -/
def quotients (a q : ℕ) : List ℕ :=
  if a = 0 then [] else q / a :: quotients (q % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)

/-- The integer `q` is the denominator of a reduced fraction whose partial quotients are at most
`A`. -/
def IsZaremba (A q : ℕ) : Prop :=
  ∃ a, a < q ∧ a.Coprime q ∧ ∀ x ∈ quotients a q, x ≤ A

/-- All powers of ten satisfy the conjecture of Zaremba with the constant five. -/
def Statement : Prop := ∀ n : ℕ, 1 ≤ n → IsZaremba 5 (10 ^ n)

/-- The same for the doubles of the powers of ten. -/
def StatementDouble : Prop := ∀ n : ℕ, IsZaremba 5 (2 * 10 ^ n)

end ZarembaTen
