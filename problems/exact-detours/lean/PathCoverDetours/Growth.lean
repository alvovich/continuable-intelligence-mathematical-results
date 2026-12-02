import PathCoverDetours.Cuts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance against transport and against order

For each fixed `k ≥ 3` the net transport of the endpoints is two for every `r`, while
their exact distance `2 r (k - b) + 2` grows without bound, so no function of the net
transport alone bounds the distance. The order of the subdivided star is
`1 + 3 ⌊k/2⌋ + k r`, and the distance is at least linear and at most twice the order.
-/

open scoped BigOperators

namespace PathCoverDetours

variable {k : ℕ}

/-- For each fixed `k ≥ 3`, no function of the net transport bounds the distance: for every
`f` some member of the family has every route longer than `f` of its transport. -/
theorem transport_does_not_bound_distance (hk : 3 ≤ k) (f : ℕ → ℕ) :
    ∃ r, 0 < r ∧ ∀ n, Route k n (source hk r) (target hk r) →
      f (transport (source hk r) (target hk r)) < n := by
  refine ⟨f 2 + 1, Nat.succ_pos _, fun n hn => ?_⟩
  rw [endpoint_transport hk]
  have hlow := (exact_distance hk (Nat.succ_pos (f 2))).2 n hn
  have hs := shift_pos hk
  nlinarith

/-- The order of the subdivided star of the family. -/
theorem card_vertex (k r : ℕ) :
    Fintype.card (Vertex (lengths k r)) = 1 + 3 * (k / 2) + k * r := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_four]
  rw [short_length k r (by decide : (0 : Fin 4) ≠ 3),
    short_length k r (by decide : (1 : Fin 4) ≠ 3),
    short_length k r (by decide : (2 : Fin 4) ≠ 3), long_length]
  ring

/-- The family requires a linear number of slides in its order: every route satisfies
`2 · order ≤ k n + 2 (1 + 3 ⌊k/2⌋)`. -/
theorem route_length_linear_lower (hk : 3 ≤ k) {r : ℕ} (hr : 0 < r) {n : ℕ}
    (hn : Route k n (source hk r) (target hk r)) :
    2 * Fintype.card (Vertex (lengths k r)) ≤ k * n + 2 * (1 + 3 * (k / 2)) := by
  rw [card_vertex]
  have hlow := (exact_distance hk hr).2 n hn
  have hs := shift_pos hk
  have hrs : r ≤ r * shift k := Nat.le_mul_of_pos_right r hs
  have h2 : 2 * r ≤ n := by linarith
  have hk2 := Nat.mul_le_mul_left k h2
  linarith

/-- The exact distance is at most twice the order. -/
theorem exact_distance_le_two_card (hk : 3 ≤ k) (r : ℕ) :
    2 * r * shift k + 2 ≤ 2 * Fintype.card (Vertex (lengths k r)) := by
  rw [card_vertex]
  have hs := Nat.mul_le_mul_left r (shift_lt hk).le
  have hc : 2 * r * shift k + 2 = 2 * (r * shift k) + 2 := by ring
  have hc' : 2 * (1 + 3 * (k / 2) + k * r) = 2 * (r * k) + 2 + 6 * (k / 2) := by ring
  rw [hc, hc']
  omega

end PathCoverDetours
