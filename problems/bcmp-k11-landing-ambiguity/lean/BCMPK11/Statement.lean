import BCMPK11.K3.Statement

/-!
# Memory bounded by the number of landings; at most `|Q|` states on 3-public games

The statement is ours. The game notions are those of M. Bojańczyk, A. Casares, S. Manthe,
P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*,
arXiv:2611.10136v1 (Definitions 10 and 18, the strategies with memory of Section 4.1), in the
module `BCMPK11.Games`. σ-histories are those of the module `BCMPK11.K3.Statement`.

Section 4.1 of arXiv:2611.10136v1 (p. 9): "A strategy for player i is a function that inputs a
finite path in the arena from the initial position to some position owned by i, and outputs an
edge that extends this path. In the following, we refer to such finite paths as histories."
Section 4.1 of arXiv:2611.10136v1 (pp. 9-10): "a strategy for Eve (for Adam, the concept is
defined symmetrically) with memory M consists of some initial memory state m0 and two functions
δ : M × E → M and σ : M × V_Eve → E, where σ(m, v) is required to have source v." Definition 18
of arXiv:2611.10136v1 (p. 14): "The labels 1, . . . , k are called priorities. For an infinite
play, let i be the maximal priority that occurs infinitely often on its edges. Then Eve wins if
the branch of the play belongs to W_i, and Adam wins otherwise."

Class: prioritized games with three priorities on a tree `D^*` with finite `D` and finite `Q`,
`W_1 = 2^ω` and `W_2 = ∅`; `W_3` is arbitrary (Borelness is not used). The initial position is
arbitrary. Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3`, so `W_1 = 2^ω` is
`G.W 0 = Set.univ`, `W_2 = ∅` is `G.W 1 = ∅`, and an edge of priority 3 is an edge with label `2`.

* A *landing* is the target position of an edge with label `2`. `lastLanding h` is the target of
  the last edge of the finite list `h` with label `2`, and the initial position if `h` has none.
* `landings σ u` is the set of `lastLanding h` over the σ-histories `h` (histories from the initial
  position consistent with Eve's strategy `σ`) that end at `u`.
* `LandingBound`: for every winning strategy `σ` of Eve and every `c : ℕ`, if at every position
  `u` the set `landings σ u` has at most `c` elements, then Eve wins with at most `c` memory states.
* `ThreePublic G P`: on every history, an edge has label `2` iff the node of its target lies in the
  set of nodes `P`.
* `PublicBound`: every 3-public game of the class that Eve wins, she wins with at most `|Q|` memory
  states.

The sets `landings σ u` are read along histories from the initial position, so a landing at a node
above the node of the initial position never enters them.
-/

set_option autoImplicit false

namespace BCMPK11

open BCMP

section Defs

variable {D Q : Type}

/-- The last landing of a finite list of edges read from the initial position: the target of the
last edge of `h` with label `2` (priority 3), and the initial position `A.init` if `h` has no such
edge. -/
def lastLanding {A : Arena D Q (Fin 3)} (h : List A.Edge) : Pos D Q :=
  ((h.filter fun e => decide (e.label = 2)).getLast?.map Arena.Edge.target).getD A.init

/-- The landings of Eve's strategy `σ` at the position `u`: the last landings `lastLanding h` of the
σ-histories `h` that end at `u`. -/
def landings {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) (u : Pos D Q) : Set (Pos D Q) :=
  {y | ∃ h : List A.Edge, BCMPK3.IsSigmaHistory A σ h ∧ A.endPos h = u ∧ lastLanding h = y}

/-- The game is 3-public for the set of nodes `P`: on every history (Section 4.1 of
arXiv:2611.10136v1, "a finite path in the arena from the initial position"), an edge has label `2`
(priority 3) iff the node of its target lies in `P`. -/
def ThreePublic (G : PrioritizedGame D Q 3) (P : Set (List D)) : Prop :=
  ∀ h : List G.toGame.arena.Edge, G.toGame.arena.IsHistory h →
    ∀ e ∈ h, (e.label = 2 ↔ e.target.1 ∈ P)

end Defs

/-- **Memory bounded by the number of landings.** For every game `G` with three priorities
(finite `D`, `Q`; `W_1 = 2^ω`, `W_2 = ∅`, i.e. `G.W 0 = Set.univ`, `G.W 1 = ∅`), every winning
strategy `σ` of Eve (a general strategy, Section 4.1 of arXiv:2611.10136v1) and every `c : ℕ`: if
at every position `u` the σ-histories ending at `u` have at most `c` distinct last landings, then
Eve wins `G` with at most `c` memory states (`WinsWithMemoryBound`, the memory of Section 4.1 of
arXiv:2611.10136v1). -/
def LandingBound : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ →
    ∀ c : ℕ, (∀ u : Pos D Q, (landings σ u).encard ≤ c) →
      WinsWithMemoryBound G.toGame .eve c

/-- **At most `|Q|` memory states on 3-public games.** For every game `G` with three priorities
(finite `D`, `Q`; `G.W 0 = Set.univ`, `G.W 1 = ∅`) and every set of nodes `P` for which `G` is
3-public: if Eve wins `G`, she wins it with at most `Fintype.card Q` memory states. -/
def PublicBound : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ P : Set (List D), ThreePublic G P →
      G.toGame.Wins .eve → WinsWithMemoryBound G.toGame .eve (Fintype.card Q)

/-- The statement: memory bounded by the number of landings, and at most `|Q|` memory states on
3-public games. -/
def Statement : Prop := LandingBound ∧ PublicBound

end BCMPK11
