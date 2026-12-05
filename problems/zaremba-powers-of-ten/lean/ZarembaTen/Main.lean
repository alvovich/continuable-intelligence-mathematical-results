import ZarembaTen.Certificates

set_option autoImplicit false

namespace ZarembaTen

/-! The recursion on the exponent and the two theorems. -/

/-- Pairs exist for all powers of ten and their doubles from the fourth power on. -/
theorem pairs (n : ℕ) (hn : 4 ≤ n) : Pair (10 ^ n) ∧ Pair (2 * 10 ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have odd (k : ℕ) (h : Pair (2 * 10 ^ k)) :
        Pair (10 ^ (2 * k + 1)) ∧ Pair (2 * 10 ^ (2 * k + 1)) := by
      refine ⟨h.half (by ring), ?_⟩
      have := h.int 4 (by omega) (by omega)
      convert this using 1
      push_cast
      ring
    have even (k : ℕ) (h : Pair (10 ^ k)) : Pair (10 ^ (2 * k)) ∧ Pair (2 * 10 ^ (2 * k)) := by
      refine ⟨by convert h.one using 1; ring, ?_⟩
      have := h.int 1 (by omega) (by omega)
      convert this using 1
      push_cast
      ring
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      · exact ⟨by norm_num; exact pair_10000, by norm_num; exact pair_20000⟩
      · exact ⟨by norm_num; exact pair_100000, by norm_num; exact pair_200000⟩
      · exact ⟨by norm_num; exact pair_1000000, by norm_num; exact pair_2000000⟩
      · exact odd 3 (by norm_num; exact pair_2000)
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact even k (ih k (by omega) (by omega)).1
      · exact odd k (ih k (by omega) (by omega)).2

/-- Every power of ten is the denominator of a reduced fraction with partial quotients at most
five. -/
theorem main : Statement := by
  intro n hn
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · exact isZaremba_word [3] 3 _ (by omega) (by simp [Letters]) (by simp [den])
    · exact isZaremba_word [5, 3, 1] 4 _ (by omega) (by simp [Letters]) (by simp [den])
    · exact isZaremba_word [5, 1, 5, 1, 1, 2, 1] 3 _ (by omega) (by simp [Letters])
        (by simp [den])
  · exact (pairs n h).1.isZaremba _ (by simp)

/-- The double of every power of ten is the denominator of a reduced fraction with partial
quotients at most five. -/
theorem main_double : StatementDouble := by
  intro n
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · exact isZaremba_word [] 2 _ (by omega) (by simp [Letters]) (by simp [den])
    · exact isZaremba_word [2, 4] 2 _ (by omega) (by simp [Letters]) (by simp [den])
    · exact isZaremba_word [3, 2, 1, 1, 3] 3 _ (by omega) (by simp [Letters]) (by simp [den])
    · exact isZaremba_word [4, 1, 5, 2, 1, 4, 1] 3 _ (by omega) (by simp [Letters])
        (by simp [den])
  · exact (pairs n h).2.isZaremba _ (by simp)

end ZarembaTen
