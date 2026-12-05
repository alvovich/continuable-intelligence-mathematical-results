# bcmp-k8-residual-index

`BCMPK8.Statement`: the residual-index theorem. For every game `G` on a tree-like arena (Definition 1, Item 1 of arXiv:2611.10136v1), with the strategies and memory of Definition 10 and Section 4.1 (directions, states and labels of any types, any winning condition), every player `pl` and every `k : ℕ`, `pl` wins `G` with at most `k` memory states iff `pl` has a winning strategy `σ` whose residual index `ι_σ(v)` is at most `k` at every position `v`. The statement is ours.

The arena is the tree-like arena of the game module (Definition 1, Item 1 of arXiv:2611.10136v1: positions `D^* × Q`, edges to children); `D`, `Q` and `Λ` are arbitrary types.

* `BCMPK8/Games.lean`: the game notions of arXiv:2611.10136v1 (Definitions 1, 10 and 18, strategies with memory of Section 4.1).
* `BCMPK8/Statement.lean`: end positions of continuations `endFrom` and paths `IsPathFrom` from a position; `endPos_append`; σ-histories `IsSigmaHistory` for any player; the residual `residual σ h`; the residuals `residuals σ v` at a position and the residual index `residualIndex σ v` (`Set.encard`, in `ℕ∞`); `Statement`.
* `BCMPK8/Shift.lean`: the forward direction (`forward`); reading a continuation that starts with an edge (`endFrom_cons`, `isPathFrom_cons`); the shift of a residual by one edge (`shift`) and `residual_append_singleton` (the residual after `h ++ [e]` is the shift of the residual after `h`).
* `BCMPK8/Backward.lean`: histories and memory along plays; `isSigmaHistory_snoc`; `nonempty_embedding_of_encard_le`; the strategy `build` with memory `Fin k` (codes `enc`, decoding `dec`, choice `chooseEdge`); the invariant `build_invariant`; `build_consistent`; the backward direction `backward`; `main : Statement`.
* `BCMPK8/Sanity.lean`: the residual on the empty continuation is the move of `σ` (`residual_nil`); the residual of a strategy with memory after `h` depends on `(endPos h, memory h)` only (`residual_toStrategy`), so its residual index is at most `|M|` (`residualIndex_toStrategy_le`), and a memoryless strategy has history-independent residuals (`residual_eq_of_subsingleton`); residuals at one position are equal iff they agree on every continuation ending at a position of `pl` (`residual_eq_iff`), and a position reached by no σ-history has index `0` (`residualIndex_eq_zero`); the facts named in the game module (`BCMP.exists_unique_isMaxInfOften`, `BCMP.Arena.IsPlay.src_eq_endPos`); at `k = 0` both sides are false for every game (`statement_zero`, `statement_zero_iff`); a model of every hypothesis: the chain game on `Unit^*` with both sides true at `k = 1` (`loop_one`) and a consistent play (`loopPlay_isPlay`, `loopPlay_consistent`); `statement_witness`.
* `BCMPK8/Consequences.lean`: the least memory as the infimum over winning strategies of the largest residual index (`leastMemory_eq`); the class `G_alt(n)` (`InGalt`), the question of a computable memory bound on it, stated and not asserted (`QuestionO1`), and its form given by the main theorem (`questionO1_iff`).

## Build

From this directory, with the pinned toolchain and Mathlib of `lakefile.toml`:

```sh
lake build
```

## Formal scope

Encoding: a residual `σ|h` is the function `residual σ h : List A.Edge → Option A.Edge` with value `some (σ.move (h ++ g) _)` on every
continuation `g` from `endPos h` (a path from that position, `IsPathFrom`) that ends at a position of `pl`, and `none` on every other
list ("undefined" in the note); the admissible lists depend on the end position only, so equality of residuals at a position is agreement
on all continuations from it. `end_x(g)` is `endFrom A x g`; `end(h)` is `A.endPos h`. `Res_σ(v)` is `residuals σ v`; `ι_σ(v)` is
`residualIndex σ v`, the `Set.encard` of `residuals σ v`, in `ℕ∞` (`ℕ ∪ {∞}` in the note). "`P` wins `G` with at most `k` memory states"
is `BCMP.WinsWithMemoryBound G pl k`; the memory set `{0, …, k-1}` is `Fin k`; `σ_S` is `S.toStrategy`; `δ^*(m_0, h)` is `S.memory h`. In
Corollary 4 the left side is `⨅ (k : ℕ) (_ : WinsWithMemoryBound G pl k), (k : ℕ∞)` and the right side
`⨅ (σ) (_ : G.IsWinning σ), ⨆ v, residualIndex σ v`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK8.main`, `BCMPK8.Statement` |
| `cor:least` | `BCMPK8.leastMemory_eq` |
| `prop:zero` | `BCMPK8.statement_zero`, `BCMPK8.statement_zero_iff`, `BCMPK8.not_winsWithMemoryBound_zero`, `BCMPK8.residualIndex_init_pos` |
| `lem:memres` | `BCMPK8.memResidual`, `BCMPK8.residual_toStrategy`, `BCMPK8.residuals_toStrategy_subset`, `BCMPK8.residualIndex_toStrategy_le`, `BCMPK8.choose_congr`, `BCMPK8.endPos_append` |
| `prop:forward` | `BCMPK8.forward` |
| `lem:shift` | `BCMPK8.shift`, `BCMPK8.residual_append_singleton`, `BCMPK8.endFrom_cons`, `BCMPK8.isPathFrom_cons` |
| `lem:snoc` | `BCMPK8.isSigmaHistory_snoc` |
| `lem:embed` | `BCMPK8.nonempty_embedding_of_encard_le` |
| `lem:dec` | `BCMPK8.dec_enc`, `BCMPK8.residual_nil`, `BCMPK8.chooseEdge_eq`, `BCMPK8.residual_mem` |
| `lem:inv` | `BCMPK8.build_invariant`, `BCMPK8.build_consistent`, `BCMPK8.hist_succ`, `BCMPK8.endPos_hist_succ`, `BCMPK8.src_eq_endPos`, `BCMPK8.memory_hist_succ` |
| `prop:backward` | `BCMPK8.backward` |
| `prop:o1` | `BCMPK8.questionO1_iff`, `BCMPK8.QuestionO1`, `BCMPK8.InGalt` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:game` (position, tree-like arena, edge, target, end position, history, play, prefix, game, strategy, consistency, winning, strategy with memory, memory after `h`, `σ_S`, winning with at most `k` memory states) | `BCMP.Pos`, `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.endPos`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Arena.hist`, `BCMP.Game`, `BCMP.Game.WonBy`, `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.WinsWithMemory`, `BCMP.WinsWithMemoryBound` |
| `def:residual` (`end_x`, path from `x`, σ-history, residual, `Res_σ(v)`, `ι_σ(v)`) | `BCMPK8.endFrom`, `BCMPK8.IsPathFrom`, `BCMPK8.endPos_append`, `BCMPK8.IsSigmaHistory`, `BCMPK8.residual`, `BCMPK8.residuals`, `BCMPK8.residualIndex` |
| `def:build` (injections `J_v`, `d`, `enc`, `dec`, `choose`, the fixed edge, `S_σ`) | `BCMPK8.enc`, `BCMPK8.dec`, `BCMPK8.chooseEdge`, `BCMPK8.chooseEdge_src`, `BCMPK8.fallbackEdge`, `BCMPK8.build`, `BCMPK8.residual_nil_mem` |
| Section 5, the class `G_alt(n)` and Question O1 (stated, not asserted) | `BCMPK8.InGalt`, `BCMPK8.QuestionO1`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.toGame`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.Game.Wins` |

The choice of the injections `J_v` in `def:build` is the term `Classical.choice (nonempty_embedding_of_encard_le (hb v))` in
`BCMPK8.backward`, and `d` is `J G.arena.init ⟨residual σ [], residual_nil_mem σ⟩`.

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: Theorem 3 and Corollary 4 in words; a prioritized game (Definition 18 of arXiv:2611.10136v1) is a game of Definition 10 of arXiv:2611.10136v1 whose arena is tree-like (Definition 1, Item 1 of arXiv:2611.10136v1), so Theorem 3 applies to it; Proposition 15 on `G_alt(n)` | `BCMPK8.main`, `BCMPK8.leastMemory_eq`, `BCMP.PrioritizedGame.toGame`, `BCMPK8.questionO1_iff` |
| Section 2, after `def:residual`: the admissible continuations depend on the end position only, so residuals at one position are equal iff they agree on every path from it that ends at a position of `P` | `BCMPK8.residual_eq_iff` |
| Section 2, after `def:residual`: a position reached by no σ-history has index `0` | `BCMPK8.residualIndex_eq_zero` |
| Section 2, after `def:residual`: `ι_σ(v_0) ≥ 1` | `BCMPK8.residualIndex_init_pos`, `BCMPK8.isSigmaHistory_nil` |
| Section 2, after `def:residual`: with a memory set of at most one element, histories with the same end position give the same residual | `BCMPK8.residual_eq_of_subsingleton` |
| Section 5, after `prop:o1`: the next question in words | `BCMPK8.questionO1_iff` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| Model of every hypothesis: the chain game on `Unit^*`, both sides true at `k = 1`, a play consistent with the memoryless strategy | `BCMPK8.loop_one`, `BCMPK8.loopGame`, `BCMPK8.loopPlay_isPlay`, `BCMPK8.loopPlay_consistent` |
| Satisfiability formula of `Statement` | `BCMPK8.statement_witness` |
| Facts named in the docstrings of the game module: the maximal value seen infinitely often exists and is unique; along a play edge `n` starts where the history of length `n` ends | `BCMP.exists_infOften`, `BCMP.exists_unique_isMaxInfOften`, `BCMP.Arena.hist_succ`, `BCMP.Arena.endPos_hist_succ`, `BCMP.Arena.IsPlay.src_eq_endPos` |

## Outside the Lean project

### Cited from the literature
* Definition 10 (p. 9), the sentences on strategies, strategies with memory, finite-memory and memoryless strategies of Section 4.1
  (pp. 9-10), Conjecture 19 and Remark 20 (p. 15) of M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite
  Trees with Quantification over Borel Sets of Branches*, arXiv:2611.10136v1, quoted in Section 1 of the note; Definition 1, Item 1
  (p. 3) is used in Sections 1 and 2 of the note, and Definition 18 (p. 14) in Sections 1 and 5.
* Definition 1 (the strategy `s^h` after a history `h`) and Observation 2, Item 4 (the strategy `s^h` of a finite-memory strategy
  is finite-memory, by restarting the implementation from the memory after `h`) of S. Le Roux, A. Pauly, *Extending Finite Memory
  Determinacy to Multiplayer Games*, arXiv:1602.08912v2, quoted in the remark after Lemma 6 of the note.
* Cardinal arithmetic from Mathlib: `Cardinal.le_def`, `Cardinal.mk_fin`, `Cardinal.toENat_le_natCast` (library use in
  `BCMPK8.nonempty_embedding_of_encard_le`).

### Reading of arXiv:2611.10136v1
* That Definitions 1, 10 and 18 and Section 4.1 are formalised in `BCMPK8/Games.lean` (Definitions 1 and 10 and Section 4.1 as read
  in the items below).
* Definition 10 speaks of "a directed graph `(V, Λ, E)`"; the games of this project are on tree-like arenas (positions `D^* × Q`, every
  edge goes to a child, Definition 1, Item 1, p. 3), with `D`, `Q` and `Λ` arbitrary types. The finiteness of `Λ` ("a finite set `Λ` of
  edge labels", p. 9) is not imposed.
* "A strategy for player `i` is a function that inputs a finite path in the arena from the initial position to some position owned by
  `i`" (p. 9) is read as `BCMP.Strategy`, defined on every finite list of edges ending at a position of the player; its values off
  histories are never consulted by `BCMP.Strategy.Consistent`.
* "a strategy that wins against every strategy of the opponent" (p. 9) is read as `BCMP.Game.IsWinning`: every play from the initial
  position consistent with the strategy is won.
* "a strategy for Eve (for Adam, the concept is defined symmetrically) with memory `M`" (pp. 9-10) is read as `BCMP.MemStrategy` for
  either player, with an update that reads the edges of both players.
* "uses at most `c_{n,k}` memory states" (Remark 20, p. 15) is read as `BCMP.WinsWithMemoryBound`: a finite memory set `M` with
  `|M| ≤ k` and a winning strategy with memory `M`.

### Reading of arXiv:1602.08912v2
* That `lem:memres` (`BCMPK8.residual_toStrategy`) uses the same restart of the memory as the proof of Observation 2, Item 4 of
  arXiv:1602.08912v2, which starts the strategic implementation from the memory reached after `h` (remark after Lemma 6 of the
  note).

### Scope
* The next question, stated in Section 5 of the note: is there a computable `c : ℕ → ℕ` such that, for every `n`, every game of
  `G_alt(n)` that Eve wins, she wins with at most `c(n)` memory states? `prop:o1` gives its equivalent form: in every such game, a
  winning strategy of Eve with residual index at most `c(n)` at every position.
