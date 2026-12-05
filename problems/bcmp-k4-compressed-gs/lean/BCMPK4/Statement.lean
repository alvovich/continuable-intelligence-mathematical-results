import BCMPK4.Games

/-!
# The compressed game `G♭_s`: `s + 2` states, and Eve needs exactly `s + 1` memory states

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over infinite trees with
quantification over Borel sets of branches*, arXiv:2611.10136v1. Page numbers are those of that PDF.

The game `G♭_s` is ours; the paper does not contain it. It is the game `G_s` of Proposition 41
(pp. 29–30) with the `s` Eve states `p_1, …, p_s` merged into one Eve state `p`. The paper's
`G_s`: "Each tree node has `2s+1` states: `s + 1` of them controlled by Adam, `q̂, q1, …, qs`; and
`s` of them controlled by Eve, `p1, …, ps`. The starting position is `(ε, q̂)`. When in state `q̂`,
Adam picks a number `i ∈ {1, …, s}`, emits priority 1, descends in direction `c_{2i−1}`, and enters
state `p_i`. When in a state `p_i`, Eve can choose to either emit priority 2 and descend in
direction `c_{2i}`, or to produce priority 3 and descend in direction `c1`; in both cases, she
enters the state `q_i`. When in a state `q_i`, Adam emits priority 1, descends in any direction from
`{c1, …, c2i}`, and enters either the state `q_i` or the state `q̂`" (pp. 29–30). "The set `W1` is
full … The set `W2` is empty … If 3 is produced infinitely often, Eve wins if and only if the
highest child direction that occurs infinitely often is even" (p. 30).

In `G_s` the state `p_i` is entered only from `q̂`, by the direction `c_{2i−1}`. So at a reachable
position with state `p_i` the level `i` is written in the last letter of the node. In `G♭_s` the
single state `p` reads the level from that letter. This is allowed by the model: positions are
pairs (node, state), and the edge relation is any relation that moves to children (Definition 1,
Item 1, p. 3: "if there is an edge from `(v, q)` to `(w, p)`, then `w` is a child of `v`. Not all
edges that move to children need to be available").

The question behind the statement. Remark 20 (p. 15) and the class of three-priority games with
`W1` full and `W2` empty: how many memory states does Eve need, as a function of the number `n` of
states? `G_s` has `n = 2s + 1` states and needs `s + 1` memory states. `G♭_s` has `n = s + 2`
states and needs `s + 1 = n − 1` memory states.

The binary tree. Definition 18 (p. 14) puts prioritized Borel games on the binary tree `2^*`.
Section 5.3 (p. 28): "These games can be simulated by prioritized Borel games over the binary
tree, in a way that adds neither priorities nor states". The second part of `Statement` is the
consequence on `2^*`: for every `n ≥ 3` there is a prioritized Borel game on the binary tree with
`n` states, three priorities, `W1` full and `W2` empty, in which Eve wins with `n − 1` memory
states and with no memory of at most `n − 2` states.

Encoding, as in the module `BCMPK4.Games`.
* Directions `C = {c1, …, c2s}` are `Fin (2 * s)`; `c_j` is the index `j - 1`.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`).
* Levels `i ∈ {1, …, s}` are `i : Fin s`; the level `i` of the paper is `i.val + 1`. Hence
  `c_{2i-1}` is the index `2 * i.val`, `c_{2i}` is the index `2 * i.val + 1`, `c_1` is the
  index `0`, and `{c1, …, c2i}` is the set of indices below `2 * (i.val + 1)`.
-/

set_option autoImplicit false

namespace BCMPK4

open BCMP

/-- The states of `G♭_s`: `q̂`, the single Eve state `p`, and `q_1, …, q_s`; `s + 2` states. -/
inductive FlatState (s : ℕ)
  /-- The state `q̂`. -/
  | hat
  /-- The single Eve state `p`, in place of `p_1, …, p_s` of `G_s`. -/
  | p
  /-- The state `q_{i+1}`. -/
  | q (i : Fin s)
  deriving DecidableEq, Fintype

/-- Ownership: `p` is Eve's; `q̂` and `q_i` are Adam's, as in `G_s` (p. 29). -/
def FlatOwner (s : ℕ) : Pos (Fin (2 * s)) (FlatState s) → Player
  | (_, .p) => .eve
  | (_, .hat) => .adam
  | (_, .q _) => .adam

/-- The edges of `G♭_s` at a node `w`.
* At `q̂`: the edges of `q̂` in `G_s`, with target `p`: label 0 (priority 1), direction `c_{2i−1}`
  for some level `i`.
* At `p`, when the last letter of `w` is `c_{2i−1}` (the index `2 * i.val`): exactly the edges of
  `p_i` in `G_s`, "either emit priority 2 and descend in direction `c_{2i}`, or … produce priority
  3 and descend in direction `c1`; in both cases, she enters the state `q_i`" (p. 29). Two levels
  never share that letter, so the level is determined by `w`.
* At `p`, when no level is written in the last letter of `w` (the root, or a last letter `c_{2i}`):
  one edge, label 0, direction `c_1`, target `q̂`, so that every position has an outgoing edge
  (p. 9). These positions are not reachable from `(ε, q̂)`: `p` is entered only from `q̂`, by a
  direction `c_{2i−1}`.
* At `q_i`: the edges of `q_i` in `G_s`: label 0, a direction from `{c1, …, c2i}`, target `q_i`
  or `q̂`. -/
def FlatEdge (s : ℕ) : Pos (Fin (2 * s)) (FlatState s) → Fin 3 → Fin (2 * s) → FlatState s → Prop
  | (_, .hat), l, d, t => ∃ i : Fin s, l = 0 ∧ d.val = 2 * i.val ∧ t = .p
  | (w, .p), l, d, t =>
    (∃ i : Fin s, w.getLast?.map Fin.val = some (2 * i.val) ∧ t = .q i ∧
        ((l = 1 ∧ d.val = 2 * i.val + 1) ∨ (l = 2 ∧ d.val = 0))) ∨
      ((∀ i : Fin s, w.getLast?.map Fin.val ≠ some (2 * i.val)) ∧ l = 0 ∧ d.val = 0 ∧ t = .hat)
  | (_, .q i), l, d, t => l = 0 ∧ d.val < 2 * (i.val + 1) ∧ (t = .q i ∨ t = .hat)

/-- Eve's set for priority 3, the set `W3` of `G_s` (p. 30): "If 3 is produced infinitely often,
Eve wins if and only if the highest child direction that occurs infinitely often is even." The
index `j` is the direction `c_{j+1}`, which is even iff `j.val + 1` is even. -/
def GsW3 (s : ℕ) : Set (Branch (Fin (2 * s))) :=
  {b | ∃ j : Fin (2 * s), IsMaxInfOften b j ∧ Even (j.val + 1)}

/-- The prioritized game `G♭_s` with three priorities on the tree of branching `2s`: start
`(ε, q̂)`, `W1` full, `W2` empty, `W3 = GsW3 s`, as in `G_s` (p. 30). Every position has an
outgoing edge only when `s ≥ 1` (at `q̂` Adam must pick a level), hence the argument `0 < s`. -/
def Gflat (s : ℕ) (hs : 0 < s) : PrioritizedGame (Fin (2 * s)) (FlatState s) 3 where
  arena :=
    { edge := FlatEdge s
      owner := FlatOwner s
      init := ([], .hat)
      total := by
        rintro ⟨w, _ | _ | i⟩
        · exact ⟨0, ⟨0, by omega⟩, .p, ⟨0, hs⟩, rfl, rfl, rfl⟩
        · by_cases h : ∃ i : Fin s, w.getLast?.map Fin.val = some (2 * i.val)
          · obtain ⟨i, hi⟩ := h
            exact ⟨2, ⟨0, by omega⟩, .q i, Or.inl ⟨i, hi, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ⟨0, ⟨0, by omega⟩, .hat, Or.inr ⟨fun i hi => h ⟨i, hi⟩, rfl, rfl, rfl⟩⟩
        · exact ⟨0, ⟨0, by omega⟩, .hat, rfl, by simp, Or.inr rfl⟩ }
  W := ![Set.univ, ∅, GsW3 s]

/-- `m(G♭_s) = s + 1` with `s + 2` states, on the tree of branching `2s`: for every `s ≥ 1`,
`G♭_s` has `s + 2` states, its three sets `W` are Borel, Eve wins it with a strategy with `s + 1`
memory states, and with no memory set of at most `s` elements. -/
def FlatMemory : Prop :=
  ∀ (s : ℕ) (hs : 0 < s),
    Fintype.card (FlatState s) = s + 2 ∧
    (Gflat s hs).IsBorel ∧
    WinsWithMemory (Gflat s hs).toGame .eve (Fin (s + 1)) ∧
    ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory (Gflat s hs).toGame .eve M

/-- The consequence on the binary tree (Definition 18, p. 14): for every `s ≥ 1` there is a
prioritized Borel game on `2^*` with `s + 2` states, three priorities, `W1` full and `W2` empty, in
which Eve wins with `s + 1` memory states and with no memory of at most `s` states. With
`n = s + 2`: for every `n ≥ 3`, a game of the class with `n` states in which Eve needs exactly
`n − 1` memory states. -/
def BinaryLowerBound : Prop :=
  ∀ (s : ℕ), 0 < s →
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = s + 2 ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅ ∧
      WinsWithMemory G.toGame .eve (Fin (s + 1)) ∧
      ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory G.toGame .eve M

/-- The statement: `m(G♭_s) = s + 1` with `s + 2` states on the tree of branching `2s`, and the
same bound on the binary tree. -/
def Statement : Prop := FlatMemory ∧ BinaryLowerBound

end BCMPK4
