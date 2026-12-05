import Mathlib

/-!
# An effective bound for the solutions of `φ(n) = φ(n+1)` in terms of `ω(n) + ω(n+1)`

Every solution `n` of `φ(n) = φ(n+1)` satisfies `m n ≤ (4m)^(2^(m-1))`, where
`m = ω(n) + ω(n+1)` is the number of distinct prime factors of `n (n + 1)`.

**The question it bears on (Erdős Problem 1003).** "Are there infinitely many solutions to
`φ(n) = φ(n+1)`, where `φ` is the Euler totient function?" In formal-conjectures (commit 8f228f29,
Apache-2.0) it is the theorem `erdos_1003 : Set.Infinite {n | φ n = φ (n + 1)}`, marked
`research open`. The problem remains open; this package does not answer it.

**Attribution.** Theorem 4 of the erdosproblemaday report on Erdős Problem 1003 (dated
2026-07-28) proves finiteness of the solutions for every fixed bound on `ω`, qualitatively and
ineffectively; the bound here is explicit. No source asks for
this bound, and the exact statement is ours.

**`Statement` in words.** For every natural number `n` with `φ n = φ (n + 1)`, writing
`m = ω n + ω (n + 1)` (`ω` is `ArithmeticFunction.cardDistinctFactors`, the number of distinct
prime factors), `m * n ≤ (4 * m) ^ (2 ^ (m - 1))`. Since `n` and `n + 1` are coprime, `m` counts
the distinct primes of `n (n + 1)`. For a fixed `m` the right side is a fixed number, so solutions
with `ω n + ω (n + 1) ≤ M` are bounded by an explicit function of `M`.

**Degenerate objects.**
* `n = 0`: `φ 0 = 0` and `φ 1 = 1`, so `0` is not a solution and the bound is not asked of it;
  no hypothesis `0 < n` is needed.
* `n = 1`: `φ 1 = φ 2 = 1`, `m = 0 + 1 = 1`, and the bound reads `1 ≤ 4`.
* `n = 3`: `φ 3 = φ 4 = 2`, `m = 2`, and the bound reads `6 ≤ 64`.
* `n = 15`: `φ 15 = φ 16 = 8`, `m = 3`, and the bound reads `45 ≤ 12 ^ 4`.
* `m = 0` occurs for no solution: one of `n`, `n + 1` is even and at least `2`. The factor `m` on
  the left keeps the statement true at `m = 0` without a division.
-/

set_option autoImplicit false

open scoped Nat ArithmeticFunction.omega

namespace TotientOmega

/-- Every solution `n` of `φ n = φ (n + 1)` satisfies `m * n ≤ (4 * m) ^ (2 ^ (m - 1))` with
`m = ω n + ω (n + 1)`. -/
def Statement : Prop :=
  ∀ n : ℕ, φ n = φ (n + 1) →
    (ω n + ω (n + 1)) * n ≤ (4 * (ω n + ω (n + 1))) ^ (2 ^ (ω n + ω (n + 1) - 1))

end TotientOmega
