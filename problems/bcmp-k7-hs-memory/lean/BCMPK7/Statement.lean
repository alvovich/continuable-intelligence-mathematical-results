import BCMPK7.Games

/-!
# The game `H_s`: `s + 1` states, and Eve needs exactly `s + 1` memory states

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over infinite trees with
quantification over Borel sets of branches*, arXiv:2611.10136v1. Page numbers are those of that PDF.

The game `H_s` is ours; the paper does not contain it. It is built from the game `G_s` of
Proposition 41 (pp. 29–30): "Each tree node has `2s+1` states: `s + 1` of them controlled by
Adam, `q̂, q1, …, qs`; and `s` of them controlled by Eve, `p1, …, ps`. The starting position is
`(ε, q̂)`. When in state `q̂`, Adam picks a number `i ∈ {1, …, s}`, emits priority 1, descends in
direction `c_{2i−1}`, and enters state `p_i`. When in a state `p_i`, Eve can choose to either emit
priority 2 and descend in direction `c_{2i}`, or to produce priority 3 and descend in direction
`c1`; in both cases, she enters the state `q_i`. When in a state `q_i`, Adam emits priority 1,
descends in any direction from `{c1, …, c2i}`, and enters either the state `q_i` or the state
`q̂`" (pp. 29–30). "The set `W1` is full … The set `W2` is empty … If 3 is produced infinitely
often, Eve wins if and only if the highest child direction that occurs infinitely often is even"
(p. 30).

`H_s` has `s + 1` states: one Eve state `p` and the Adam states `q_1, …, q_s`; there is no `q̂`.
* The `s` Eve states `p_1, …, p_s` are merged into `p`. Eve's options at `p` are read from the last
  letter of the node: at a node ending in `c_{2j−1}` they are the options of `p_j`.
* The state `q̂` is removed. From every `q_i` Adam may request any level `j ∈ {1, …, s}`: he
  descends in direction `c_{2j−1}` and enters `p` (the move of `q̂`, made directly from `q_i`).
* From `q_i` Adam may also descend in a direction from `{c1, …, c2i}` and stay in `q_i` (filler)
  or enter a state `q_{i'}` with `i' < i` (switch). Every Adam edge has priority 1.
* The start is `(ε, q_s)`; the winning sets are those of `G_s`.

The edge relation is any relation that moves to children (Definition 1, Item 1, p. 3: "if there is
an edge from `(v, q)` to `(w, p)`, then `w` is a child of `v`. Not all edges that move to children
need to be available"), so reading the level from the node is allowed by the model.

The question behind the statement. Remark 20 (p. 15) and the class of three-priority games with
`W1` full and `W2` empty: how many memory states does Eve need, as a function of the number `n` of
states? `H_s` has `n = s + 1` states and needs `s + 1 = n` memory states.

The binary tree. Definition 18 (p. 14) puts prioritized Borel games on the binary tree `2^*`.
Section 5.3 (p. 28): "These games can be simulated by prioritized Borel games over the binary
tree, in a way that adds neither priorities nor states". The second part of `Statement` is the
consequence on `2^*`: for every `n ≥ 2` there is a prioritized Borel game on the binary tree with
`n` states, three priorities, `W1` full and `W2` empty, in which Eve wins with `n` memory states
and with no memory of at most `n − 1` states.

Encoding, as in the module `BCMPK7.Games`.
* Directions `C = {c1, …, c2s}` are `Fin (2 * s)`; `c_j` is the index `j - 1`.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`).
* Levels `i ∈ {1, …, s}` are `i : Fin s`; the level `i` of the paper is `i.val + 1`. Hence
  `c_{2i-1}` is the index `2 * i.val`, `c_{2i}` is the index `2 * i.val + 1`, `c_1` is the
  index `0`, and `{c1, …, c2i}` is the set of indices below `2 * (i.val + 1)`. The state `q_s` is
  `q ⟨s - 1, _⟩`.
-/

set_option autoImplicit false

namespace BCMPK7

open BCMP

/-- The states of `H_s`: the single Eve state `p` and the Adam states `q_1, …, q_s`; `s + 1`
states. -/
inductive HState (s : ℕ)
  /-- The Eve state `p`. -/
  | p
  /-- The Adam state `q_{i+1}`. -/
  | q (i : Fin s)
  deriving DecidableEq, Fintype

/-- Ownership: `p` is Eve's, every `q_i` is Adam's. -/
def HOwner (s : ℕ) : Pos (Fin (2 * s)) (HState s) → Player
  | (_, .p) => .eve
  | (_, .q _) => .adam

/-- The edges of `H_s` at a node `w`.
* At `q_i`, every edge has label 0 (priority 1), and is one of:
  - filler: a direction from `{c1, …, c2i}`, target `q_i`;
  - switch: a direction from `{c1, …, c2i}`, target `q_{i'}` with `i' < i`;
  - request: the direction `c_{2j−1}` for some level `j ∈ {1, …, s}`, target `p`.
* At `p`, when the last letter of `w` is `c_{2j−1}` (the index `2 * j.val`): the options of `p_j`
  in `G_s`, "either emit priority 2 and descend in direction `c_{2j}`, or … produce priority 3 and
  descend in direction `c1`; in both cases, she enters the state `q_j`" (p. 29). Two levels never
  share that letter, so the level is determined by `w`.
* At `p`, when no level is written in the last letter of `w` (the root, or a last letter `c_{2j}`):
  one edge, label 0, direction `c_1`, target `q_1`, so that every position has an outgoing edge
  (p. 9). These positions are not reachable from `(ε, q_s)`: `p` is entered only by a request,
  whose direction is some `c_{2j−1}`. -/
def HEdge (s : ℕ) : Pos (Fin (2 * s)) (HState s) → Fin 3 → Fin (2 * s) → HState s → Prop
  | (_, .q i), l, d, t =>
    l = 0 ∧
      ((d.val < 2 * (i.val + 1) ∧ (t = .q i ∨ ∃ i' : Fin s, i' < i ∧ t = .q i')) ∨
        ∃ j : Fin s, d.val = 2 * j.val ∧ t = .p)
  | (w, .p), l, d, t =>
    (∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val) ∧ t = .q j ∧
        ((l = 1 ∧ d.val = 2 * j.val + 1) ∨ (l = 2 ∧ d.val = 0))) ∨
      ((∀ j : Fin s, w.getLast?.map Fin.val ≠ some (2 * j.val)) ∧ l = 0 ∧ d.val = 0 ∧
        ∃ j : Fin s, j.val = 0 ∧ t = .q j)

/-- Eve's set for priority 3, the set `W3` of `G_s` (p. 30): "If 3 is produced infinitely often,
Eve wins if and only if the highest child direction that occurs infinitely often is even." The
index `j` is the direction `c_{j+1}`, which is even iff `j.val + 1` is even. -/
def GsW3 (s : ℕ) : Set (Branch (Fin (2 * s))) :=
  {b | ∃ j : Fin (2 * s), IsMaxInfOften b j ∧ Even (j.val + 1)}

/-- The prioritized game `H_s` with three priorities on the tree of branching `2s`: start
`(ε, q_s)`, `W1` full, `W2` empty, `W3 = GsW3 s`, as in `G_s` (p. 30). The state `q_s` and every
outgoing edge exist only when `s ≥ 1`, hence the argument `0 < s`. -/
def Hs (s : ℕ) (hs : 0 < s) : PrioritizedGame (Fin (2 * s)) (HState s) 3 where
  arena :=
    { edge := HEdge s
      owner := HOwner s
      init := ([], .q ⟨s - 1, by omega⟩)
      total := by
        rintro ⟨w, _ | i⟩
        · by_cases h : ∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val)
          · obtain ⟨j, hj⟩ := h
            exact ⟨2, ⟨0, by omega⟩, .q j, Or.inl ⟨j, hj, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ⟨0, ⟨0, by omega⟩, .q ⟨0, hs⟩,
              Or.inr ⟨fun j hj => h ⟨j, hj⟩, rfl, rfl, ⟨0, hs⟩, rfl, rfl⟩⟩
        · exact ⟨0, ⟨0, by omega⟩, .q i, rfl, Or.inl ⟨by simp, Or.inl rfl⟩⟩ }
  W := ![Set.univ, ∅, GsW3 s]

/-- `m(H_s) = s + 1` with `s + 1` states, on the tree of branching `2s`: for every `s ≥ 1`, `H_s`
has `s + 1` states, its three sets `W` are Borel, Eve wins it with a strategy with `s + 1` memory
states, and with no memory set of at most `s` elements. -/
def HsMemory : Prop :=
  ∀ (s : ℕ) (hs : 0 < s),
    Fintype.card (HState s) = s + 1 ∧
    (Hs s hs).IsBorel ∧
    WinsWithMemory (Hs s hs).toGame .eve (Fin (s + 1)) ∧
    ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory (Hs s hs).toGame .eve M

/-- The consequence on the binary tree (Definition 18, p. 14): for every `s ≥ 1` there is a
prioritized Borel game on `2^*` with `s + 1` states, three priorities, `W1` full and `W2` empty, in
which Eve wins with `s + 1` memory states and with no memory of at most `s` states. With
`n = s + 1`: for every `n ≥ 2`, a game of the class with `n` states in which Eve needs exactly `n`
memory states. -/
def BinaryLowerBoundN : Prop :=
  ∀ (s : ℕ), 0 < s →
    ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
      Fintype.card Q = s + 1 ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅ ∧
      WinsWithMemory G.toGame .eve (Fin (s + 1)) ∧
      ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory G.toGame .eve M

/-- The statement: `m(H_s) = s + 1` with `s + 1` states on the tree of branching `2s`, and the same
bound on the binary tree. -/
def Statement : Prop := HsMemory ∧ BinaryLowerBoundN

end BCMPK7
