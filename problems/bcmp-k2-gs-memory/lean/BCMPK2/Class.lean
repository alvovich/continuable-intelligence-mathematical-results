import BCMPK2.Main
import BCMPK2.Sanity

/-!
# The class `G_alt(k, n)` and consequences of `main` for memory bounds

* `InGaltDir n G`: the class `G_alt(k, n)` of the note, prioritized games with three priorities on
  the tree with the `k` directions `Fin k`, with at most `n` states, Borel sets, `W_1 = C^ω` and
  `W_2 = ∅`.
* `gs_inGaltDir`: `G_s` lies in `G_alt(2s, 2s + 1)`.
* `isLeast_memoryBound`: the least `c` such that Eve wins `G_s` with at most `c` memory states is
  `s + 1`.
* `bound_ge`: every `c : ℕ → ℕ` such that every game of `G_alt(2s, n)` that Eve wins, she wins with
  at most `c n` memory states, satisfies `s + 1 ≤ c (2s + 1)`; `bound_ge_two_dirs` is the case
  `s = 1`, the tree with two directions, and gives `2 ≤ c 3`.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

/-- The class `G_alt(k, n)`: a prioritized game with three priorities on the tree with directions
`Fin k` is in `G_alt(k, n)` when it has at most `n` states, its sets are Borel, `W_1 = C^ω` and
`W_2 = ∅`. -/
def InGaltDir {k : ℕ} {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame (Fin k) Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- `G_s` lies in `G_alt(2s, 2s + 1)`. -/
theorem gs_inGaltDir (s : ℕ) (hs : 0 < s) : InGaltDir (2 * s + 1) (Gs s hs) :=
  ⟨(card_gsState s).le, isBorel s hs, rfl, rfl⟩

/-- Eve wins `G_s`. -/
theorem gs_eve_wins (s : ℕ) (hs : 0 < s) : (Gs s hs).toGame.Wins .eve :=
  let ⟨S, hS⟩ := upper s hs
  ⟨S.toStrategy, hS⟩

/-- The least size of a memory set with which Eve wins `G_s` is `s + 1`. -/
theorem isLeast_memoryBound (s : ℕ) (hs : 0 < s) :
    IsLeast {c : ℕ | WinsWithMemoryBound (Gs s hs).toGame .eve c} (s + 1) := by
  refine ⟨⟨Fin (s + 1), inferInstance, by simp, upper s hs⟩, fun c hc => ?_⟩
  obtain ⟨M, hM, hcard, hw⟩ := hc
  by_contra hlt
  exact @lower s hs M hM (by omega) hw

/-- Every memory bound for the class `G_alt(2s, ·)` is at least `s + 1` at `2s + 1`. -/
theorem bound_ge (s : ℕ) (hs : 0 < s) (c : ℕ → ℕ)
    (hc : ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame (Fin (2 * s)) Q 3),
      InGaltDir n G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)) :
    s + 1 ≤ c (2 * s + 1) :=
  (isLeast_memoryBound s hs).2 (hc (2 * s + 1) (GsState s) (Gs s hs) (gs_inGaltDir s hs)
    (gs_eve_wins s hs))

/-- The case `s = 1`: on the tree with two directions, every memory bound for the class
`G_alt(2, ·)` is at least `2` at `3`. -/
theorem bound_ge_two_dirs (c : ℕ → ℕ)
    (hc : ∀ (n : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame (Fin 2) Q 3),
      InGaltDir n G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c n)) :
    2 ≤ c 3 :=
  bound_ge 1 Nat.one_pos c hc

end BCMPK2
