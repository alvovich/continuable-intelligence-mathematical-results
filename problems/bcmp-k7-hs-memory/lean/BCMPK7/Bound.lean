import BCMPK7.Main

/-!
# The class `G_alt(n)` and the memory bound `n`

* `InAlt n G`: the class `G_alt(n)` of the note, prioritized games on the binary tree with three
  priorities, at most `n` states, Borel sets, `W_1 = 2^ω` and `W_2 = ∅`.
* `exists_alt_isLeast`: for every `n ≥ 2` there is a game of `G_alt(n)` with `n` states that Eve
  wins, and the least size of a memory set with which she wins it is `n`.
* `bound_ge`: every `c : ℕ → ℕ` such that for every `m`, every game of `G_alt(m)` that Eve wins,
  she wins with at most `c m` memory states, satisfies `n ≤ c n` for every `n ≥ 2`.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP

/-- The class `G_alt(n)`: a prioritized game on the binary tree with three priorities is in
`G_alt(n)` when it has at most `n` states, its sets are Borel, `W_1 = 2^ω` and `W_2 = ∅`. -/
def InAlt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- For every `n ≥ 2` there is a game of `G_alt(n)` with `n` states that Eve wins, and the least
size of a memory set with which Eve wins it is `n`. -/
theorem exists_alt_isLeast (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = n ∧ InAlt n G ∧ G.toGame.Wins .eve ∧
      IsLeast {c : ℕ | WinsWithMemoryBound G.toGame .eve c} n := by
  obtain ⟨Q, hQ, G, hcard, hB, hU, hE, hup, hlow⟩ := main.2 (n - 1) (by omega)
  have hn' : n - 1 + 1 = n := by omega
  refine ⟨Q, hQ, G, hcard.trans hn', ⟨(hcard.trans hn').le, hB, hU, hE⟩, ?_,
    ⟨⟨Fin (n - 1 + 1), inferInstance, by rw [Fintype.card_fin]; omega, hup⟩, fun c hc => ?_⟩⟩
  · obtain ⟨S, hS⟩ := hup
    exact ⟨S.toStrategy, hS⟩
  · obtain ⟨M, hM, hcardM, hw⟩ := hc
    by_contra hlt
    exact @hlow M hM (by omega) hw

/-- Every `c` such that for every `m`, every game of `G_alt(m)` that Eve wins, she wins with at
most `c m` memory states, satisfies `n ≤ c n` at every `n ≥ 2`. -/
theorem bound_ge (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ (m : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3),
      InAlt m G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c m)) :
    n ≤ c n := by
  obtain ⟨Q, hQ, G, -, hin, hwin, -, hlb⟩ := exists_alt_isLeast n hn
  exact hlb (hc n Q G hin hwin)

end BCMPK7
