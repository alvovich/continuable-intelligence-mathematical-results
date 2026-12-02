import ArborescenceDistances.LocalQuotient

/-!
# Cardinality and cut bounds used in the algorithms
-/

namespace ArborescenceDistances

open Finset

/-- A vector with `p` binary coordinates and `q` bounded counts has the indicated capacity. -/
theorem encoded_card_le {X : Type*} [Fintype X] {p q k : ℕ}
    (encode : X → (Fin p → Bool) × (Fin q → Fin (k + 1))) (h : Function.Injective encode) :
    Fintype.card X ≤ 2 ^ p * (k + 1) ^ q := by
  simpa using Fintype.card_le_of_injective encode h

/-- The simple-digraph capacity bound makes the corresponding nonempty cut automatic. -/
theorem cut_at_least_k {u k internal entering : ℕ} (hu : 0 < u) (huk : u ≤ k)
    (hdegree : entering + internal = k * u) (hinternal : internal ≤ u * (u - 1)) :
    k ≤ entering := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  have hm : (v + 1) * v ≤ k * v := Nat.mul_le_mul_right v huk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hinternal hdegree
  rw [Nat.mul_add, Nat.mul_one] at hdegree
  omega

/-- With more than one source vertex, a simple source block of size at most `k`
can be feasible only at saturation. -/
theorem source_saturation {t k selected available : ℕ} (htk : t ≤ k)
    (hs : selected = k * (t - 1)) (hle : selected ≤ available)
    (ha : available ≤ t * (t - 1)) : selected = available := by
  exact le_antisymm hle (ha.trans (by simpa [hs] using Nat.mul_le_mul_right (t - 1) htk))

end ArborescenceDistances
