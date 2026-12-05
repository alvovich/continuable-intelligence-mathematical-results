import BCMPK10.Games

/-!
# Reset at top-priority edges

The statement is ours. The game notions are those of M. Bojańczyk, A. Casares, S. Manthe,
P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*,
arXiv:2611.10136v1, in the module `BCMPK10.Games`: games and strategies (Definition 10 and
Section 4.1, pp. 9–10), strategies with memory (Section 4.1, pp. 9–10) and prioritized games
(Definition 18, p. 14).

**Theorem (reset at top-priority edges).** Let `G` be a prioritized game with `k + 1` priorities
on a tree-like arena with finitely many directions and states, and let a player `pl` win `G` with
a strategy with memory `S = (M, m0, δ, σ)`. Then there is a map `μ` from positions to memory states
such that the strategy `S_μ = (M, m0, δ_μ, σ)` with

  `δ_μ(m, e) = μ(target e)` if `e` has the top priority `k + 1`, and `δ_μ(m, e) = δ(m, e)`
  otherwise,

is winning as well. So after each edge of top priority the memory of `S_μ` is a function of the
position reached, and between two such edges it is updated by `δ`.

Encoding.
* The top priority `k + 1` is the label `Fin.last k : Fin (k + 1)` (the label `i` is the priority
  `i.val + 1`, `PrioritizedGame.priority`).
* `resetAt S μ` is `S_μ`. It has the same memory type, initial state and choice as `S`; only the
  update differs, and only at edges whose label is `Fin.last k`.
* The sets `W i` are arbitrary: neither Borelness nor any other condition on them is assumed.
  The winner of a play depends only on its branch and on its maximal priority seen infinitely
  often (Definition 18, Item 2, p. 14), and this is all the theorem uses.

Degenerate values. For `k = 0` (one priority) every edge has the top priority, so the memory of
`S_μ` after a nonempty history is `μ` of its end position (`BCMPK10.resetAt_memory_one` in the
sanity file); this is the shape of Proposition 23 of arXiv:2611.10136v1 ("In every prioritized
Borel game with one priority, the winner has a memoryless strategy", p. 16), cited from there and
not claimed here. The existential over `μ` is not met by every map:
`BCMPK10.resetAt_not_winning` in the sanity file gives a game, a winning `S` and a map `μ` for
which `S_μ` loses.
-/

set_option autoImplicit false

namespace BCMPK10

open BCMP

/-- The strategy `S_μ`: the strategy with memory `S` whose memory is reset to `μ(target e)` at
every edge `e` of top priority `k + 1` (the label `Fin.last k`), with the same memory type, initial
memory state and choice. Section 4.1 (p. 10): a strategy with memory "consists of some initial
memory state `m0` and two functions `δ : M × E → M` and `σ : M × V_Eve → E`"; `S_μ` keeps `m0`
and `σ` and replaces `δ` by `δ_μ`. -/
def resetAt {D Q : Type} {k : ℕ} {A : Arena D Q (Fin (k + 1))} {pl : Player} {M : Type}
    (S : MemStrategy A pl M) (μ : Pos D Q → M) : MemStrategy A pl M where
  init := S.init
  update m e := if e.label = Fin.last k then μ e.target else S.update m e
  choose := S.choose
  choose_src := S.choose_src

/-- **Theorem (reset at top-priority edges).** For finite types of directions `D` and states `Q`,
every `k : ℕ`, every prioritized game `G` with `k + 1` priorities (Definition 18, p. 14, with any
sets `W i`), every player `pl`, every memory type `M` and every strategy with memory `S` of `pl`
(Section 4.1, pp. 9–10) that is winning in `G` (Definition 10, p. 9), there is a map
`μ : Pos D Q → M` such that `resetAt S μ` is winning in `G`. -/
def Statement : Prop :=
  ∀ (D Q : Type) [Finite D] [Finite Q] (k : ℕ) (G : PrioritizedGame D Q (k + 1)) (pl : Player)
    (M : Type) (S : MemStrategy G.arena pl M), G.toGame.IsWinning S.toStrategy →
    ∃ μ : Pos D Q → M, G.toGame.IsWinning (resetAt S μ).toStrategy

end BCMPK10
