import BCMPK5.Main

/-!
# The block length, the class `B_alt(n)` of binary games and the memory bound at `2s + 1`

* `nonempty_code_clog`: an injective code of `D` by binary words of length `max 1 ⌈log₂ |D|⌉`;
  `max_one_clog`: for `|D| ≥ 2` that length is `⌈log₂ |D|⌉`.
* `InBinAlt n G`: the class `B_alt(n)` of the note, prioritized games on the binary tree with three
  priorities, at most `n` states, Borel sets, `W_1 = 2^ω` and `W_2 = ∅`.
* `exists_binAlt_isLeast`: for every `s` there is a game of `B_alt(2s + 1)` with `2s + 1` states
  that Eve wins, and the least `c` such that she wins it with at most `c` memory states is `s + 1`.
* `bound_ge_bin`: every `c : ℕ → ℕ` such that every game of `B_alt(n)` that Eve wins, she wins with
  at most `c n` memory states, satisfies `s + 1 ≤ c (2s + 1)`; `bound_ge_bin_three` is the case
  `s = 1`.
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-- An injective code of the directions by binary words of length `max 1 ⌈log₂ |D|⌉`. -/
theorem nonempty_code_clog (D : Type) [Fintype D] :
    Nonempty (D ↪ (Fin (max 1 (Nat.clog 2 (Fintype.card D))) → Bool)) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc Fintype.card D ≤ 2 ^ Nat.clog 2 (Fintype.card D) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ max 1 (Nat.clog 2 (Fintype.card D)) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-- For at least two directions the block length `max 1 ⌈log₂ |D|⌉` is `⌈log₂ |D|⌉`, so a block
has `⌈log₂ |D|⌉ - 1` intermediate levels. -/
theorem max_one_clog (D : Type) [Fintype D] (h : 2 ≤ Fintype.card D) :
    max 1 (Nat.clog 2 (Fintype.card D)) = Nat.clog 2 (Fintype.card D) :=
  max_eq_right (Nat.clog_pos (by norm_num) (by omega))

/-- The class `B_alt(n)`: a prioritized game on the binary tree with three priorities is in
`B_alt(n)` when it has at most `n` states, its sets are Borel, `W_1 = 2^ω` and `W_2 = ∅`. -/
def InBinAlt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- For every `s` there is a game of `B_alt(2s + 1)` with `2s + 1` states that Eve wins, and the
least size of a memory set with which she wins it is `s + 1`. -/
theorem exists_binAlt_isLeast (s : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = 2 * s + 1 ∧ InBinAlt (2 * s + 1) G ∧ G.toGame.Wins .eve ∧
      IsLeast {c : ℕ | WinsWithMemoryBound G.toGame .eve c} (s + 1) := by
  obtain ⟨Q, hQ, G, hcard, hB, hU, hE, hup, hlow⟩ := prop41Binary s
  refine ⟨Q, hQ, G, hcard, ⟨hcard.le, hB, hU, hE⟩, ?_,
    ⟨⟨Fin (s + 1), inferInstance, by simp, hup⟩, fun c hc => ?_⟩⟩
  · obtain ⟨S, hS⟩ := hup
    exact ⟨S.toStrategy, hS⟩
  · obtain ⟨M, hM, hcardM, hw⟩ := hc
    by_contra hlt
    exact @hlow M hM (by omega) hw

/-- Every memory bound for the classes `B_alt(·)` is at least `s + 1` at `2s + 1`. -/
theorem bound_ge_bin (s : ℕ) (c : ℕ → ℕ)
    (hc : ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3),
      InBinAlt n G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)) :
    s + 1 ≤ c (2 * s + 1) := by
  obtain ⟨Q, hQ, G, -, hin, hwin, -, hlb⟩ := exists_binAlt_isLeast s
  exact hlb (hc (2 * s + 1) Q G hin hwin)

/-- The case `s = 1`: every memory bound for the classes `B_alt(·)` is at least `2` at `3`. -/
theorem bound_ge_bin_three (c : ℕ → ℕ)
    (hc : ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3),
      InBinAlt n G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)) :
    2 ≤ c 3 :=
  bound_ge_bin 1 c hc

end BCMPK5
