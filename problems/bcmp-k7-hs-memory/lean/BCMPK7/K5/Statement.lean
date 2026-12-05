import BCMPK7.Games

/-!
# Binary simulation of `C`-branching prioritized games, and Proposition 41 on the binary tree

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over infinite trees with
quantification over Borel sets of branches*, arXiv:2611.10136v1. Page numbers are those of that PDF.

Section 5.3 (pp. 27–28): "For a cleaner presentation of the lower bounds, we use prioritized Borel
games where the branching of the tree may be greater than 2, but still finite and bounded.
Formally, we let the set of positions be a subset of `C^* × Q`, where `C` is a finite set of child
directions. These games can be simulated by prioritized Borel games over the binary tree, in a way
that adds neither priorities nor states: it suffices to introduce `⌈log |C|⌉ − 1` intermediate
levels between each two nodes of the tree of a given `C`-branching game."

Definition 18 (p. 14): "A prioritized Borel game is defined in the same way as a Muller-Borel game,
except that the set of edge labels is `{1, . . . , k}`, for some `k ∈ ℕ`, and the winning condition
in Item 2 of Definition 1 is replaced by: 2. Prioritized Borel condition. The winning condition is
described by a sequence of Borel sets `W1, . . . , Wk ⊆ 2^ω`. The labels `1, . . . , k` are called
priorities. For an infinite play, let `i` be the maximal priority that occurs infinitely often on
its edges. Then Eve wins if the branch of the play belongs to `Wi`, and Adam wins otherwise."

Proposition 41 (p. 29): "For every `s`, there is a prioritized Borel game using three priorities
where Eve requires `s + 1` memory states to win." The game `G_s` given for it (p. 29): "Each tree
node has `2s+1` states", it is played on "a tree with branching `2 · s`", and "The set `W1` is
full … The set `W2` is empty" (p. 30). The parenthesis of p. 29: "(Actually, Eve can win using
`s + 1` memory states.)"

Encoding. A `C`-branching game is a `PrioritizedGame D Q k` with a finite type `D` of directions;
a game of Definition 18 is the case `D = Bool`. Priorities `1, …, k` are the labels `Fin k`
(priority `= label + 1`), so `W 0` is `W1` and `W 1` is `W2`. "Eve wins with memory `M`" is
`WinsWithMemory G.toGame .eve M` (Section 4.1, pp. 9–10).
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-- **The binary simulation** (Section 5.3, p. 28): a prioritized game on the tree `D^*` with `D`
finite "can be simulated by prioritized Borel games over the binary tree, in a way that adds
neither priorities nor states".

Reading of the sentence.
* "over the binary tree": the simulating game `G'` is a `PrioritizedGame Bool Q k`.
* "adds neither priorities nor states": `G'` has the same type of states `Q` and the same number
  `k` of priorities as `G`.
* "simulated": the winning sets of `G'` are the preimages `dec ⁻¹' (G.W i)` of those of `G` under
  one continuous map `dec : 2^ω → D^ω` (a decoding of binary branches), and, for both players and
  every type `M` of memory states, the player wins `G` with memory `M` iff the player wins `G'`
  with memory `M`. So the memory needed by either player is the same in both games, which is the
  use the paper makes of the sentence (lower bounds on memory, Section 5.3).

Continuity of `dec` gives that `G'.W i` is Borel when `G.W i` is, that `G'.W i = 2^ω` when
`G.W i = D^ω`, and that `G'.W i = ∅` when `G.W i = ∅`; these are lemmas of the accompanying note
on the binary simulation.

The existential is not met by a fixed game: the accompanying note on the binary simulation shows
that no single binary game with one state and one priority has the memory profile of every such
game.

Degenerate cases: for `k = 0`, for empty `D` and for empty `Q` there is no arena (no label, no
direction, no initial position respectively), so the quantifier over `G` is empty. The states `Q`
are not required to be finite: the statement covers the finite `Q` of Definition 1 and more. -/
def BinarySimulation : Prop :=
  ∀ (D Q : Type) [Fintype D] (k : ℕ) (G : PrioritizedGame D Q k),
    ∃ (G' : PrioritizedGame Bool Q k) (dec : Branch Bool → Branch D),
      @Continuous (Branch Bool) (Branch D) (branchTopology Bool) (branchTopology D) dec ∧
      (∀ i : Fin k, G'.W i = dec ⁻¹' G.W i) ∧
      ∀ (pl : Player) (M : Type), WinsWithMemory G.toGame pl M ↔ WinsWithMemory G'.toGame pl M

/-- **Proposition 41 on the binary tree** (p. 29), in the form of Definition 18: for every `s`
there is a prioritized Borel game on `2^*` with three priorities where Eve requires `s + 1`
memory states to win.

* "prioritized Borel game" of Definition 18: a `PrioritizedGame Bool Q 3` with finite `Q` and
  Borel sets `W1, W2, W3` (`G.IsBorel`).
* The game has `2s + 1` states and `W1` full, `W2` empty, as the game `G_s` of p. 29–30; so it
  lies in the class of three-priority games with `W1 = 2^ω` and `W2 = ∅`.
* "Eve requires `s + 1` memory states to win": Eve has no winning strategy with a memory of at most
  `s` states; together with the parenthesis of p. 29, Eve wins with `s + 1` memory states.

The quantifier is over every `s : ℕ`, as in "For every `s`". For `s = 0` the claim is that some
one-state game is won by Eve with one memory state; it holds (accompanying note on the binary
simulation). -/
def Prop41Binary : Prop :=
  ∀ s : ℕ, ∃ (Q : Type) (_ : Fintype Q) (G : PrioritizedGame Bool Q 3),
    Fintype.card Q = 2 * s + 1 ∧ G.IsBorel ∧ G.W 0 = Set.univ ∧ G.W 1 = ∅ ∧
    WinsWithMemory G.toGame .eve (Fin (s + 1)) ∧
    ∀ (M : Type) [Fintype M], Fintype.card M ≤ s → ¬ WinsWithMemory G.toGame .eve M

/-- The statement: the binary simulation of p. 28 and Proposition 41 on the binary
tree with `2s + 1` states, `W1` full and `W2` empty. -/
def Statement : Prop := BinarySimulation ∧ Prop41Binary

end BCMPK5
