import Mathlib

/-!
# Tree-like games of Bojańczyk, Casares, Manthe and Parys

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over infinite trees with
quantification over Borel sets of branches*, arXiv:2611.10136v1. Page numbers below are those of
that PDF.

This module states Definitions 1, 10 and 18, the strategies with memory of Section 4.1, and
Conjectures 2 and 19. The conjectures are stated as `def … : Prop` and are not asserted.

Shape of the encoding.
* Directions: a finite alphabet `D`. A node is a word `List D`; the children of `v` are the nodes
  `v ++ [d]`. The classes of Definitions 1 and 18 are the case `D = Bool` (the tree `2^*`). A
  general `D` is kept because the game `G_s` of Proposition 41 is formally defined on a tree with
  branching `2s` (p. 29, "the players construct a branch in a tree with branching 2 · s").
* Positions are pairs `List D × Q`. An edge goes from `(v, q)` to `(v ++ [d], p)`. So the clause
  "Edges of the game can only move to child nodes" (Definition 1, Item 1, p. 3) is built into the
  type of the edge relation, and every relation allowed by that clause has exactly one encoding.
* An edge is a complete record: source, label, direction, target state and a proof that it belongs
  to the arena. Memory reads these complete edges ("finite state transducers reading the edges in
  the game", p. 9).
-/

set_option autoImplicit false

namespace BCMP

/-- The two players. Definition 10, Item 2 (p. 9): "an ownership function of type
`V → {Adam, Eve}`". -/
inductive Player
  | adam
  | eve
  deriving DecidableEq

/-- A node of the tree `D^*`. Definition 1, Item 1 (p. 3) uses `2^*`, the case `D = Bool`. -/
abbrev Node (D : Type) : Type := List D

/-- Positions of a tree-like arena. Definition 1, Item 1 (p. 3): "The set of positions is
`2^* × Q` for a finite set `Q`." Finiteness of `Q` is imposed where the classes are quantified
(`Conjecture2`, `Conjecture19`). -/
abbrev Pos (D Q : Type) : Type := Node D × Q

/-- Infinite branches of the tree, the space `2^ω` of Definition 1 when `D = Bool`. -/
abbrev Branch (D : Type) : Type := ℕ → D

/-- A tree-like arena with edge labels in `Λ` (Definition 10, Items 1–3, p. 9, together with
Definition 1, Item 1, p. 3).

* `edge x l d p` says that there is an edge with label `l` from the position `x = (v, q)` to the
  position `(v ++ [d], p)`. Definition 1, Item 1: "if there is an edge from `(v, q)` to `(w, p)`,
  then `w` is a child of `v`. Not all edges that move to children need to be available."
* `owner`: Definition 10, Item 2, "an ownership function of type `V → {Adam, Eve}`".
* `init`: Definition 10, Item 3, "an initial position `v0 ∈ V`"; it is an arbitrary position.
* `total`: p. 9, "We assume that in the arena, every position has at least one outgoing edge."

Definition 10 asks for "a finite set `Λ` of edge labels". The structure does not carry that
condition; the classes use `Λ = Unit` (Definition 1, p. 9: "Whenever edge labels are not
explicitly specified, we use a singleton set of edge labels") and `Λ = Fin k` (Definition 18). -/
structure Arena (D Q Λ : Type) where
  /-- The labelled edge relation: an edge from `x` with label `l` to `(x.1 ++ [d], p)`. -/
  edge : Pos D Q → Λ → D → Q → Prop
  /-- The owner of each position. -/
  owner : Pos D Q → Player
  /-- The initial position. -/
  init : Pos D Q
  /-- Every position has at least one outgoing edge. -/
  total : ∀ x : Pos D Q, ∃ (l : Λ) (d : D) (p : Q), edge x l d p

namespace Arena

variable {D Q Λ : Type}

/-- An edge of the arena as a complete record: source, label, direction, target state, and a
proof that the edge is in the arena. Section 4.1 (p. 9): "a relation `E ⊆ V × Λ × V`"; memory
"reading the edges in the game" reads these records. -/
structure Edge (A : Arena D Q Λ) where
  /-- The source position. -/
  src : Pos D Q
  /-- The label. -/
  label : Λ
  /-- The direction of the child that the edge moves to. -/
  dir : D
  /-- The target state. -/
  tgt : Q
  /-- The edge belongs to the arena. -/
  legal : A.edge src label dir tgt

/-- The target position `(v ++ [d], p)` of an edge from `(v, q)`. -/
def Edge.target {A : Arena D Q Λ} (e : A.Edge) : Pos D Q := (e.src.1 ++ [e.dir], e.tgt)

/-- The last position of a finite sequence of edges read from the initial position: the initial
position for the empty sequence, otherwise the target of the last edge. -/
def endPos (A : Arena D Q Λ) (h : List A.Edge) : Pos D Q :=
  (h.getLast?.map Edge.target).getD A.init

/-- A finite path from the initial position (a "history", p. 9: "a finite path in the arena from
the initial position"). Edge `i` starts where the first `i` edges end. -/
def IsHistory (A : Arena D Q Λ) (h : List A.Edge) : Prop :=
  ∀ (i : ℕ) (hi : i < h.length), (h[i]'hi).src = A.endPos (h.take i)

/-- An infinite path starting in the initial position (Definition 10, Item 4, p. 9: "every
infinite path starting in `v0`"). Edge `n` is the move made at step `n`. -/
def IsPlay (A : Arena D Q Λ) (π : ℕ → A.Edge) : Prop :=
  (π 0).src = A.init ∧ ∀ n, (π (n + 1)).src = (π n).target

/-- The first `n` edges of an infinite sequence of edges. -/
def hist (A : Arena D Q Λ) (π : ℕ → A.Edge) (n : ℕ) : List A.Edge := (List.range n).map π

/-- The branch of a play: the initial node `w0` followed by the directions of the edges.
Definition 18 (p. 14) speaks of "the branch of the play"; the nodes visited by a play from
`(w0, q0)` are the prefixes of this branch of length at least `|w0|`. -/
def branch (A : Arena D Q Λ) (π : ℕ → A.Edge) : Branch D := fun n =>
  if h : n < A.init.1.length then A.init.1[n]'h else (π (n - A.init.1.length)).dir

/-- The state of the position visited at step `n` (the source of edge `n`; along a play this is
the `n`-th position, see `IsPlay.src_eq_endPos` in the sanity file). -/
def stateAt (A : Arena D Q Λ) (π : ℕ → A.Edge) (n : ℕ) : Q := (π n).src.2

end Arena

/-- A strategy for player `pl` (Section 4.1, p. 9): "A strategy for player `i` is a function that
inputs a finite path in the arena from the initial position to some position owned by `i`, and
outputs an edge that extends this path."

Departure, recorded: `move` is defined on every finite sequence of edges whose end position is
owned by `pl`, not only on histories. Its values off histories are never consulted
(`Strategy.Consistent` evaluates it on prefixes of plays only), so the notion of winning is
unchanged. -/
structure Strategy {D Q Λ : Type} (A : Arena D Q Λ) (pl : Player) where
  /-- The edge chosen after a finite path ending in a position of `pl`. -/
  move : (h : List A.Edge) → A.owner (A.endPos h) = pl → A.Edge
  /-- The chosen edge extends the path: its source is the end position. -/
  move_src : ∀ (h : List A.Edge) (ho : A.owner (A.endPos h) = pl), (move h ho).src = A.endPos h

/-- A play is consistent with a strategy of `pl` if at every step that starts in a position of
`pl` the play takes the edge chosen by the strategy on the history so far. -/
def Strategy.Consistent {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} (σ : Strategy A pl)
    (π : ℕ → A.Edge) : Prop :=
  ∀ (n : ℕ) (ho : A.owner (A.endPos (A.hist π n)) = pl), π n = σ.move (A.hist π n) ho

/-- A strategy with memory `M` for player `pl` (Section 4.1, pp. 9–10): "a strategy for Eve (for
Adam, the concept is defined symmetrically) with memory `M` consists of some initial memory state
`m0` and two functions `δ : M × E → M` and `σ : M × V_Eve → E`, where `σ(m, v)` is required to
have source `v`."

`init` is `m0`, `update` is `δ` (curried; it reads complete edges of both players), `choose` is
`σ` (a position of `pl` is a position `v` with a proof that `pl` owns it), and `choose_src` is the
requirement on the source. -/
structure MemStrategy {D Q Λ : Type} (A : Arena D Q Λ) (pl : Player) (M : Type) where
  /-- The initial memory state `m0`. -/
  init : M
  /-- The memory update `δ : M × E → M`. -/
  update : M → A.Edge → M
  /-- The choice `σ : M × V_pl → E`. -/
  choose : M → (v : Pos D Q) → A.owner v = pl → A.Edge
  /-- "`σ(m, v)` is required to have source `v`." -/
  choose_src : ∀ (m : M) (v : Pos D Q) (hv : A.owner v = pl), (choose m v hv).src = v

namespace MemStrategy

variable {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} {M : Type}

/-- The memory state after reading a finite sequence of edges, starting from `m0` ("The first
function is used to update the memory along a play (as in a deterministic automaton)", p. 10). -/
def memory (S : MemStrategy A pl M) (h : List A.Edge) : M := h.foldl S.update S.init

/-- The strategy produced by a strategy with memory: after a history `h`, play `σ(m, v)` where `m`
is the memory after `h` and `v` is the end position of `h`. This is the link "finite-memory
strategies … are strategies that are produced by finite state transducers reading the edges in
the game" (p. 9). -/
def toStrategy (S : MemStrategy A pl M) : Strategy A pl where
  move h ho := S.choose (S.memory h) (A.endPos h) ho
  move_src h ho := S.choose_src (S.memory h) (A.endPos h) ho

end MemStrategy

/-- A game (Definition 10, p. 9): an arena with an initial position and "a winning condition `W`,
which assigns a winner in `{Adam, Eve}` to every infinite path starting in `v0`". The condition is
given as the set of infinite paths won by Eve; Adam wins the other ones. It is consulted on plays
only. -/
structure Game (D Q Λ : Type) where
  /-- The arena, with ownership and initial position. -/
  arena : Arena D Q Λ
  /-- Eve wins the infinite path `π`; otherwise Adam wins it. -/
  eveWins : (ℕ → arena.Edge) → Prop

namespace Game

variable {D Q Λ : Type}

/-- The player `pl` wins the infinite path `π`. -/
def WonBy (G : Game D Q Λ) : Player → (ℕ → G.arena.Edge) → Prop
  | .eve, π => G.eveWins π
  | .adam, π => ¬ G.eveWins π

/-- A winning strategy for `pl`: every play consistent with it is won by `pl`.

Section 4.1 (p. 9) says "a strategy that wins against every strategy of the opponent". The two
readings agree, because the play consistent with `σ` that one wants to realise is produced by the
opponent strategy that follows it; this equivalence is not used below. -/
def IsWinning (G : Game D Q Λ) {pl : Player} (σ : Strategy G.arena pl) : Prop :=
  ∀ π : ℕ → G.arena.Edge, G.arena.IsPlay π → σ.Consistent π → G.WonBy pl π

/-- "Globally, a player wins if they have a winning strategy" (p. 9). -/
def Wins (G : Game D Q Λ) (pl : Player) : Prop :=
  ∃ σ : Strategy G.arena pl, G.IsWinning σ

end Game

/-- The player `pl` wins `G` with a strategy with memory `M` (Section 4.1, pp. 9–10). -/
def WinsWithMemory {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) (M : Type) : Prop :=
  ∃ S : MemStrategy G.arena pl M, G.IsWinning S.toStrategy

/-- The player `pl` wins `G` with at most `c` memory states. "A finite-memory strategy is one where
the memory set `M` is finite. A memoryless strategy is the special case of a strategy with finite
memory in which the set `M` has one element only" (p. 10). Degenerate values: `c = 0` is never met,
since `M` contains `m0`; `c = 1` is winning with a memoryless strategy. -/
def WinsWithMemoryBound {D Q Λ : Type} (G : Game D Q Λ) (pl : Player) (c : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ c ∧ WinsWithMemory G pl M

/-- The topology of `D^ω`: the product of discrete topologies, given explicitly, so that it does not
depend on any topology instance on `D`. -/
@[instance_reducible]
def branchTopology (D : Type) : TopologicalSpace (Branch D) :=
  @Pi.topologicalSpace ℕ (fun _ => D) (fun _ => ⊥)

/-- The Borel σ-algebra of `branchTopology`. -/
@[instance_reducible]
def branchBorel (D : Type) : MeasurableSpace (Branch D) :=
  @borel (Branch D) (branchTopology D)

/-- A Borel set of branches, "a Borel set `B ⊆ 2^ω`" (Definition 1, Item 2, p. 3), for the product
of discrete topologies on `D^ω`. -/
def IsBorelBranchSet {D : Type} (B : Set (Branch D)) : Prop :=
  @MeasurableSet (Branch D) (branchBorel D) B

/-- The value `a` occurs infinitely often in the sequence `f`. -/
def InfOften {α : Type} (f : ℕ → α) (a : α) : Prop := {n | f n = a}.Infinite

/-- `a` is the maximal value occurring infinitely often in `f` (Definition 18, p. 14: "let `i` be
the maximal priority that occurs infinitely often on its edges"). -/
def IsMaxInfOften {α : Type} [LinearOrder α] (f : ℕ → α) (a : α) : Prop :=
  InfOften f a ∧ ∀ b, InfOften f b → b ≤ a

/-- A prioritized game with `k` priorities on the tree `D^*` (Definition 18, p. 14): "the set of
edge labels is `{1, …, k}`, for some `k ∈ ℕ`", and "a sequence of … sets `W1, …, Wk ⊆ 2^ω`".

Labels are `Fin k`: the label `i : Fin k` is the priority `i.val + 1` (`priority`), and `W i` is
the set `W_{i.val+1}` of the paper. The order of `Fin k` is the order of priorities. Borelness of
the sets is the predicate `IsBorel`, so that a statement about a concrete game can assert it. -/
structure PrioritizedGame (D Q : Type) (k : ℕ) where
  /-- The arena; its edge labels are the priorities. -/
  arena : Arena D Q (Fin k)
  /-- `W i` is the set `W_{i.val+1}` of branches won by Eve when `i.val+1` is the maximal
  priority seen infinitely often. -/
  W : Fin k → Set (Branch D)

namespace PrioritizedGame

variable {D Q : Type} {k : ℕ}

/-- The priority carried by the label `i : Fin k`: "The labels `1, …, k` are called priorities"
(p. 14). -/
def priority (i : Fin k) : ℕ := i.val + 1

/-- The sets `W1, …, Wk` are Borel (Definition 18: "a sequence of Borel sets"). -/
def IsBorel (G : PrioritizedGame D Q k) : Prop := ∀ i : Fin k, IsBorelBranchSet (G.W i)

/-- The prioritized Borel condition (Definition 18, Item 2, p. 14): "For an infinite play, let `i`
be the maximal priority that occurs infinitely often on its edges. Then Eve wins if the branch of
the play belongs to `W_i`, and Adam wins otherwise." Such an `i` exists and is unique
(`exists_unique_isMaxInfOften` in the sanity file), so the existential is that `i`. -/
def eveWins (G : PrioritizedGame D Q k) (π : ℕ → G.arena.Edge) : Prop :=
  ∃ i : Fin k, IsMaxInfOften (fun n => (π n).label) i ∧ G.arena.branch π ∈ G.W i

/-- The game of Definition 10 given by a prioritized game. -/
def toGame (G : PrioritizedGame D Q k) : Game D Q (Fin k) := ⟨G.arena, G.eveWins⟩

end PrioritizedGame

/-- Formulas of the Muller–Borel condition (Definition 1, Item 2, p. 3): "a finite Boolean
combination of two kinds of conditions: (Büchi) `q ∈ Q` is seen infinitely often; (Borel) the
branch belongs to a Borel set `B ⊆ 2^ω`". A formula is a finite tree, so the combination is
finite. Borelness of the atoms is the predicate `MBFormula.IsBorel`. -/
inductive MBFormula (D Q : Type)
  /-- (Büchi) the state `q` is seen infinitely often. -/
  | buchi (q : Q)
  /-- (Borel) the branch belongs to `B`. -/
  | borel (B : Set (Branch D))
  /-- Negation. -/
  | not (φ : MBFormula D Q)
  /-- Conjunction. -/
  | and (φ ψ : MBFormula D Q)
  /-- Disjunction. -/
  | or (φ ψ : MBFormula D Q)

namespace MBFormula

variable {D Q Λ : Type}

/-- Every Borel atom of the formula is a Borel set of branches. -/
def IsBorel : MBFormula D Q → Prop
  | buchi _ => True
  | borel B => IsBorelBranchSet B
  | not φ => φ.IsBorel
  | and φ ψ => φ.IsBorel ∧ ψ.IsBorel
  | or φ ψ => φ.IsBorel ∧ ψ.IsBorel

/-- The formula holds on the infinite path `π`. "`q` is seen infinitely often" means that a
position with state `q` is visited at infinitely many steps. -/
def Holds (A : Arena D Q Λ) (π : ℕ → A.Edge) : MBFormula D Q → Prop
  | buchi q => InfOften (A.stateAt π) q
  | borel B => A.branch π ∈ B
  | not φ => ¬ φ.Holds A π
  | and φ ψ => φ.Holds A π ∧ ψ.Holds A π
  | or φ ψ => φ.Holds A π ∨ ψ.Holds A π

end MBFormula

/-- A Muller–Borel game on the tree `D^*` (Definition 1, p. 3); the class of the paper is
`D = Bool`. Edge labels are the singleton `Unit` (p. 9: "Whenever edge labels are not explicitly
specified, we use a singleton set of edge labels"). The winning condition is a formula that Eve
wins on. -/
structure MullerBorelGame (D Q : Type) where
  /-- The tree-like arena with a singleton set of edge labels. -/
  arena : Arena D Q Unit
  /-- The Muller–Borel condition, Eve's side. -/
  cond : MBFormula D Q

namespace MullerBorelGame

variable {D Q : Type}

/-- Every Borel atom of the condition is Borel. -/
def IsBorel (G : MullerBorelGame D Q) : Prop := G.cond.IsBorel

/-- The game of Definition 10 given by a Muller–Borel game. -/
def toGame (G : MullerBorelGame D Q) : Game D Q Unit := ⟨G.arena, fun π => G.cond.Holds G.arena π⟩

end MullerBorelGame

/-- **Conjecture 2** (p. 3), stated and not asserted: "For every Muller-Borel game, one of the
players has a winning strategy that uses finite memory. Furthermore, an upper bound on the memory
size can be computed based on the size of `Q`."

The two sentences are the two conjuncts, in the order of the text. "For every Muller-Borel game"
ranges over every finite type `Q`, every arena on `2^* × Q` with singleton labels (every edge
relation, ownership and initial position) and every condition whose Borel atoms are Borel.
"computed based on the size of `Q`" is a computable `c : ℕ → ℕ` evaluated at `|Q|`.

Degenerate classes: for empty `Q` there is no position, hence no arena (no initial position), and
both conjuncts are vacuous for that `Q`. -/
def Conjecture2 : Prop :=
  (∀ (Q : Type) [Fintype Q] (G : MullerBorelGame Bool Q), G.IsBorel →
      ∃ pl : Player, ∃ M : Type, Finite M ∧ WinsWithMemory G.toGame pl M) ∧
  ∃ c : ℕ → ℕ, Computable c ∧
    ∀ (Q : Type) [Fintype Q] (G : MullerBorelGame Bool Q), G.IsBorel →
      ∃ pl : Player, WinsWithMemoryBound G.toGame pl (c (Fintype.card Q))

/-- **Conjecture 19** (p. 15), stated and not asserted: "For every prioritized Borel game, one of
the players has a winning strategy that uses finite memory. Furthermore, an upper bound on the
memory size can be computed based on the number of states (i.e., elements of `Q`) and number of
priorities."

The two sentences are the two conjuncts, in the order of the text. "For every prioritized Borel
game" ranges over every finite type `Q`, every `k : ℕ`, every arena on `2^* × Q` with labels
`Fin k` (every edge relation, ownership and initial position) and every family of Borel sets
`W`. The bound is a computable `c : ℕ → ℕ → ℕ` evaluated at `(|Q|, k)`.

Degenerate classes: for empty `Q` there is no arena (no initial position); for `k = 0` there is
no label, so no position has an outgoing edge and there is no arena. Both conjuncts are vacuous
in these cases. -/
def Conjecture19 : Prop :=
  (∀ (Q : Type) [Fintype Q] (k : ℕ) (G : PrioritizedGame Bool Q k), G.IsBorel →
      ∃ pl : Player, ∃ M : Type, Finite M ∧ WinsWithMemory G.toGame pl M) ∧
  ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧
    ∀ (Q : Type) [Fintype Q] (k : ℕ) (G : PrioritizedGame Bool Q k), G.IsBorel →
      ∃ pl : Player, WinsWithMemoryBound G.toGame pl (c (Fintype.card Q) k)

end BCMP
