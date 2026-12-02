import VicinalCapacity.HalfGraphs

/-! # The exponent of the half-graph family

For `d = 2r` and `n = 2rL` the family has `(L + 1)^r` maximal prefix vectors, all in one
component of the graph of Theorem 1. This attains the exponent `⌊d/2⌋` as `L` grows, so
listing the vertices of the reachable component has no uniform bound `f(d) n^c` with `c`
fixed.
-/

namespace VicinalCapacity

open Relation

variable {r L n : ℕ}

private theorem le_two_mul (hr : 1 ≤ r) : L ≤ 2 * r * L :=
  Nat.le_mul_of_pos_left L (by omega)

/-- The reachable component of any maximal prefix vector of the family contains all
`(L + 1)^r` maximal prefix vectors. -/
theorem half_component_card (hLn : L ≤ n) (a : Cap (halfGraph r L) n) :
    Nat.card {b : Cap (halfGraph r L) n //
      ReflTransGen (fun x y : Cap (halfGraph r L) n => Near (r * L) x.1 y.1) a b} =
      (L + 1) ^ r := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun b => half_cap_graph_connected hLn a b),
    Nat.card_eq_fintype_card, half_cap_count hLn]

/-- With `d = 2r` and `n = 2rL`, the number of maximal prefix vectors is at least
`n^⌊d/2⌋ / d^⌊d/2⌋`: the exponent `⌊d/2⌋` is attained. -/
theorem half_exponent_attained (hr : 1 ≤ r) :
    (2 * r * L) ^ ((2 * r) / 2) ≤
      (2 * r) ^ ((2 * r) / 2) * Fintype.card (Cap (halfGraph r L) (2 * r * L)) := by
  rw [half_cap_count (le_two_mul hr), Nat.mul_div_cancel_left r Nat.two_pos,
    mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) r)

/-- For every function `f` and every fixed exponent `c` there are `r ≥ 1` and `L ≥ 2` such
that the reachable component of every maximal prefix vector of the graph on `n = 2rL`
vertices with Dilworth number `d = 2r` has more than `f(d) n^c` vertices. -/
theorem no_uniform_polynomial_bound (f : ℕ → ℕ) (c : ℕ) :
    ∃ r L : ℕ, 1 ≤ r ∧ 2 ≤ L ∧ ∀ a : Cap (halfGraph r L) (2 * r * L),
      f (2 * r) * (2 * r * L) ^ c <
        Nat.card {b : Cap (halfGraph r L) (2 * r * L) //
          ReflTransGen (fun x y : Cap (halfGraph r L) (2 * r * L) =>
            Near (r * L) x.1 y.1) a b} := by
  set M := f (2 * (c + 1)) * (2 * (c + 1)) ^ c
  refine ⟨c + 1, M + 2, by omega, by omega, fun a => ?_⟩
  rw [half_component_card (le_two_mul (by omega)) a]
  have hpos : 0 < (M + 2) ^ c := pow_pos (by omega) c
  calc f (2 * (c + 1)) * (2 * (c + 1) * (M + 2)) ^ c = M * (M + 2) ^ c := by
        rw [mul_pow, ← mul_assoc]
    _ < (M + 2 + 1) * (M + 2) ^ c := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ ≤ (M + 2 + 1) * (M + 2 + 1) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) c)
    _ = (M + 2 + 1) ^ (c + 1) := by rw [pow_succ, mul_comm]

end VicinalCapacity
