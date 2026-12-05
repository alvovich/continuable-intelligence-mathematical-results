import BCMPK4.Main

/-!
# Facts of the note on `G♭_s`, the class `G_alt(n)` and the memory bound `n − 1`

* `reach_flat_p`: in `G♭_s`, a reachable position with state `p` sits at a node whose last letter
  is `c_{2i−1}` for some level `i`; so the edge of `p` kept for totality is never on a play.
* `gs_flat_W`, `gs_flat_init`: `G_s` and `G♭_s` have the same sets `W`, and the initial positions
  correspond under the state map `flatOf` and the recovery `gsOf` (item (1) of Lemma 11 of the
  note).
* `InAlt n G`: the class `G_alt(n)` of the note, prioritized games on the binary tree with three
  priorities, at most `n` states, Borel sets, `W_1 = 2^ω` and `W_2 = ∅`.
* `exists_alt_isLeast`: for every `n ≥ 3` there is a game of `G_alt(n)` with `n` states that Eve
  wins, and the least size of a memory set with which she wins it is `n − 1`.
* `bound_ge`: every `c : ℕ → ℕ` such that every game of `G_alt(m)` that Eve wins, she wins with at
  most `c m` memory states, satisfies `n − 1 ≤ c n` for every `n ≥ 3`; `bound_ge_odd` is the case
  `n = 2s + 1`.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

variable {s : ℕ}

/-- In `G♭_s`, a reachable position with state `p` sits at a node whose last letter is
`c_{2i−1}` (the index `2 * i.val`) for some level `i`. -/
theorem reach_flat_p (hs : 0 < s) {x : Pos (Fin (2 * s)) (FlatState s)}
    (h : Reach (Gflat s hs).arena x) :
    x.2 = .p → ∃ i : Fin s, x.1.getLast?.map Fin.val = some (2 * i.val) := by
  induction h with
  | init => intro hi; cases hi
  | @step x l d t hx he _ =>
    intro ht
    obtain ⟨w, q⟩ := x
    change t = .p at ht
    subst ht
    exact (flatEdge_into_p (he : FlatEdge s (w, q) l d .p)).2

/-- `G_s` and `G♭_s` have the same sets `W_1, W_2, W_3`. -/
theorem gs_flat_W (hs : 0 < s) : (BCMPK2.Gs s hs).W = (Gflat s hs).W := rfl

/-- The initial position of `G♭_s` is the image of that of `G_s` under `flatOf`, and `gsOf`
recovers the initial state `q̂` of `G_s`. -/
theorem gs_flat_init (hs : 0 < s) :
    (Gflat s hs).arena.init =
        ((BCMPK2.Gs s hs).arena.init.1, flatOf s (BCMPK2.Gs s hs).arena.init.2) ∧
      gsOf s hs (Gflat s hs).arena.init = (BCMPK2.Gs s hs).arena.init.2 :=
  ⟨rfl, rfl⟩

/-- The class `G_alt(n)`: a prioritized game on the binary tree with three priorities is in
`G_alt(n)` when it has at most `n` states, its sets are Borel, `W_1 = 2^ω` and `W_2 = ∅`. -/
def InAlt {Q : Type} [Fintype Q] (n : ℕ) (G : PrioritizedGame Bool Q 3) : Prop :=
  Fintype.card Q ≤ n ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅

/-- For every `n ≥ 3` there is a game of `G_alt(n)` with `n` states that Eve wins, and the least
size of a memory set with which she wins it is `n − 1`. -/
theorem exists_alt_isLeast (n : ℕ) (hn : 3 ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = n ∧ InAlt n G ∧ G.toGame.Wins .eve ∧
      IsLeast {c : ℕ | WinsWithMemoryBound G.toGame .eve c} (n - 1) := by
  obtain ⟨Q, hQ, G, hcard, hB, hU, hE, hup, hlow⟩ := main.2 (n - 2) (by omega)
  have hn' : n - 2 + 2 = n := by omega
  refine ⟨Q, hQ, G, hcard.trans hn', ⟨(hcard.trans hn').le, hB, hU, hE⟩, ?_,
    ⟨⟨Fin (n - 2 + 1), inferInstance, by rw [Fintype.card_fin]; omega, hup⟩, fun c hc => ?_⟩⟩
  · obtain ⟨S, hS⟩ := hup
    exact ⟨S.toStrategy, hS⟩
  · obtain ⟨M, hM, hcardM, hw⟩ := hc
    by_contra hlt
    exact @hlow M hM (by omega) hw

/-- Every memory bound for the classes `G_alt(·)` is at least `n − 1` at every `n ≥ 3`. -/
theorem bound_ge (n : ℕ) (hn : 3 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ (m : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3),
      InAlt m G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c m)) :
    n - 1 ≤ c n := by
  obtain ⟨Q, hQ, G, -, hin, hwin, -, hlb⟩ := exists_alt_isLeast n hn
  exact hlb (hc n Q G hin hwin)

/-- The case `n = 2s + 1`, `s ≥ 1`: every memory bound for the classes `G_alt(·)` is at least `2s`
at `2s + 1`. -/
theorem bound_ge_odd (hs : 0 < s) (c : ℕ → ℕ)
    (hc : ∀ (m : ℕ) (Q : Type) [Fintype Q] (G : PrioritizedGame Bool Q 3),
      InAlt m G → G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (c m)) :
    2 * s ≤ c (2 * s + 1) := by
  have := bound_ge (2 * s + 1) (by omega) c hc
  omega

end BCMPK4
