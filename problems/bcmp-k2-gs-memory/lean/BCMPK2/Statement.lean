import BCMPK2.Games

/-!
# The game `G_s` needs exactly `s + 1` memory states

Source: arXiv:2611.10136v1, Section 5.3.2 (pp. 29–30): Proposition 41, the formal definition of the
game `G_s`, the parenthesis "Actually, Eve can win using `s + 1` memory states" (p. 29), and
Lemma 42 (p. 30): "Eve cannot win the game `G_s` using `s` memory states."

Encoding of the paper's names.
* Directions `C = {c1, …, c2s}` are `Fin (2 * s)`; `c_j` is the index `j - 1`.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`).
* Levels `i ∈ {1, …, s}` are `i : Fin s`; the level `i` of the paper is `i.val + 1`. Hence
  `c_{2i-1}` is the index `2 * i.val`, `c_{2i}` is the index `2 * i.val + 1`, `c_1` is the
  index `0`, and `{c1, …, c2i}` is the set of indices below `2 * (i.val + 1)`.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP

/-- The states of `G_s` (p. 29): "Each tree node has `2s+1` states: `s + 1` of them controlled by
Adam, `q̂, q1, …, qs`; and `s` of them controlled by Eve, `p1, …, ps`." -/
inductive GsState (s : ℕ)
  /-- The state `q̂`. -/
  | hat
  /-- The state `q_{i+1}`. -/
  | q (i : Fin s)
  /-- The state `p_{i+1}`. -/
  | p (i : Fin s)
  deriving DecidableEq

/-- Ownership (p. 29): `q̂` and `q_i` are Adam's, `p_i` are Eve's. -/
def GsOwner (s : ℕ) : Pos (Fin (2 * s)) (GsState s) → Player
  | (_, .p _) => .eve
  | (_, .hat) => .adam
  | (_, .q _) => .adam

/-- The edges of `G_s` (pp. 29–30), at every node `w`:
* "When in state `q̂`, Adam picks a number `i ∈ {1, …, s}`, emits priority 1, descends in direction
  `c_{2i−1}`, and enters state `p_i`."
* "When in a state `p_i`, Eve can choose to either emit priority 2 and descend in direction
  `c_{2i}`, or to produce priority 3 and descend in direction `c1`; in both cases, she enters the
  state `q_i`."
* "When in a state `q_i`, Adam emits priority 1, descends in any direction from `{c1, …, c2i}`, and
  enters either the state `q_i` or the state `q̂`." -/
def GsEdge (s : ℕ) : Pos (Fin (2 * s)) (GsState s) → Fin 3 → Fin (2 * s) → GsState s → Prop
  | (_, .hat), l, d, t => ∃ i : Fin s, l = 0 ∧ d.val = 2 * i.val ∧ t = .p i
  | (_, .p i), l, d, t =>
    t = .q i ∧ ((l = 1 ∧ d.val = 2 * i.val + 1) ∨ (l = 2 ∧ d.val = 0))
  | (_, .q i), l, d, t => l = 0 ∧ d.val < 2 * (i.val + 1) ∧ (t = .q i ∨ t = .hat)

/-- Eve's set for priority 3 (p. 30): "If 3 is produced infinitely often, Eve wins if and only if
the highest child direction that occurs infinitely often is even." The index `j` is the direction
`c_{j+1}`, which is even iff `j.val + 1` is even. -/
def GsW3 (s : ℕ) : Set (Branch (Fin (2 * s))) :=
  {b | ∃ j : Fin (2 * s), IsMaxInfOften b j ∧ Even (j.val + 1)}

/-- The prioritized game `G_s` with three priorities (pp. 29–30). "The starting position is
`(ε, q̂)`." "The set `W1` is full … The set `W2` is empty". Every position has an outgoing edge
only when `s ≥ 1` (at `q̂` Adam must pick a level), hence the argument `0 < s`. -/
def Gs (s : ℕ) (hs : 0 < s) : PrioritizedGame (Fin (2 * s)) (GsState s) 3 where
  arena :=
    { edge := GsEdge s
      owner := GsOwner s
      init := ([], .hat)
      total := by
        rintro ⟨w, _ | i | i⟩
        · exact ⟨0, ⟨0, by omega⟩, .p ⟨0, hs⟩, ⟨0, hs⟩, rfl, rfl, rfl⟩
        · exact ⟨0, ⟨0, by omega⟩, .hat, rfl, by simp, Or.inr rfl⟩
        · exact ⟨2, ⟨0, by omega⟩, .q i, rfl, Or.inr ⟨rfl, rfl⟩⟩ }
  W := ![Set.univ, ∅, GsW3 s]

/-- `m(G_s) = s + 1` for every `s ≥ 1`: the three sets `W` are Borel, Eve wins `G_s` with a strategy
with `s + 1` memory states (the parenthesis "Actually, Eve can win using `s + 1` memory states",
p. 29), and with no memory set of at most `s` elements (Lemma 42, p. 30). -/
def Statement : Prop :=
  ∀ (s : ℕ) (hs : 0 < s),
    (Gs s hs).IsBorel ∧
    WinsWithMemory (Gs s hs).toGame .eve (Fin (s + 1)) ∧
    ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory (Gs s hs).toGame .eve M

end BCMPK2
