# A three-priority game with s+2 states in which Eve needs exactly s+1 memory states

This Lean project accompanies the note "A three-priority game with s+2 states in which Eve needs exactly s+1 memory states"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK4
```

## Modules

* `BCMPK4/Games.lean`: tree-like arenas on `D^*` for a type `D` of directions, strategies with memory, prioritized games
  (Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1, with page references in the docstrings), and Conjectures 2 and 19
  (stated, not asserted).
* `BCMPK4/Statement.lean`: the game `G♭_s` (`Gflat`), `FlatMemory`, `BinaryLowerBound` and `Statement`, with the sentences of the
  paper they rest on quoted in the docstrings.
* `BCMPK4/Sanity.lean`: the number of states of `G♭_s`, the edges into and out of `p`, degenerate data, regression guards at `s = 1`,
  and the model of the telescope of `Statement`.
* `BCMPK4/Transfer.lean`: reachable positions, the simulation lemma and the transfer of strategies with memory.
* `BCMPK4/Flat.lean`: `G_s` and `G♭_s` meet the hypotheses of the transfer; `flatMemory`.
* `BCMPK4/Binary.lean`: the binary part of the statement from a binary simulation.
* `BCMPK4/Main.lean`: `main : Statement`.
* `BCMPK4/Bound.lean`: reachable positions of `G♭_s` with state `p`, the sets and initial positions of `G_s` and `G♭_s`, the class
  `G_alt(n)` and the memory bound `n − 1`.
* `BCMPK4/K2/*.lean`: the Lean modules of the accompanying note on `G_s` (namespace `BCMPK2`), with the import lines renamed to this
  project.
* `BCMPK4/K5/*.lean`: the Lean modules of the accompanying note on the binary simulation that `binarySimulation` needs (namespace
  `BCMPK5`), with the import lines renamed to this project.

## Formal scope

Encoding: the directions `c_1, …, c_2s` are `Fin (2 * s)`, with `c_j` the index `j - 1`; the priorities `1, 2, 3` are the labels
`0, 1, 2 : Fin 3` (priority = label + 1); the level `i ∈ {1, …, s}` is the value `i.val + 1` of `i : Fin s`, so `c_{2i-1}` is the
index `2 * i.val` and `c_{2i}` the index `2 * i.val + 1`. `G.W 0`, `G.W 1`, `G.W 2` are `W_1`, `W_2`, `W_3`. "`last(w) = c_{2i-1}`"
is `w.getLast?.map Fin.val = some (2 * i.val)`. "Player `pl` wins `G` with memory `M`" is `BCMP.WinsWithMemory G.toGame pl M`; a memory
set `{0, …, s}` is `Fin (s + 1)`; "a finite `M` with `|M| ≤ s`" is a type `M` with `Fintype M` and `Fintype.card M ≤ s`. In the note,
`φ` is `BCMPK4.flatOf s`, `ψ` is `BCMPK4.gsOf s hs`, `λ` is `BCMPK4.lvl s hs`, `ι` is `BCMPK4.Transfer.pmF`, `κ` is
`BCMPK4.Transfer.pmB`, `fwd` and `bwd` are `BCMPK4.Transfer.fwd` and `BCMPK4.Transfer.bwd`.

`Statement` is `FlatMemory ∧ BinaryLowerBound`.
* `FlatMemory`: for every `s` with `0 < s`, `Fintype.card (FlatState s) = s + 2`, `(Gflat s hs).IsBorel`,
  `WinsWithMemory (Gflat s hs).toGame .eve (Fin (s + 1))`, and for every type `M` with `Fintype M` and `Fintype.card M ≤ s`,
  `¬ WinsWithMemory (Gflat s hs).toGame .eve M`.
* `BinaryLowerBound`: for every `s` with `0 < s` there are a finite type `Q` and a `PrioritizedGame Bool Q 3` with
  `Fintype.card Q = s + 2`, Borel sets, `W 0 = Set.univ`, `W 1 = ∅`, in which Eve wins with `Fin (s + 1)` and with no memory of at
  most `s` elements.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK4.main`, `BCMPK4.Statement`, `BCMPK4.FlatMemory`, `BCMPK4.BinaryLowerBound` |
| `thm:gs` | `BCMPK2.main`, `BCMPK2.Statement` |
| `lem:flat` | (1) `BCMPK4.card_flatState`; (2) `BCMPK4.flatEdge_into_p`; (3) `BCMPK4.flatEdge_p_request`; (4) `BCMPK4.reach_flat_p` |
| `lem:sim` | `BCMPK4.winsWithMemory_of_sim`, `BCMPK4.pullback`, `BCMPK4.pullback_choose`, `BCMPK4.anyEdge` |
| `thm:transfer` | `BCMPK4.winsWithMemory_transfer`, `BCMPK4.Transfer`, `BCMPK4.Transfer.psi_pmF`, `BCMPK4.Transfer.Good`, `BCMPK4.Transfer.fwd`, `BCMPK4.Transfer.bwd`, `BCMPK4.Transfer.fwd_bwd`, `BCMPK4.Transfer.bwd_fwd`, `BCMPK4.wonBy_congr`, `BCMPK4.Transfer.wins_of_wins'`, `BCMPK4.Transfer.wins'_of_wins` |
| `lem:reachgs` | `BCMPK4.reach_p` |
| `lem:hyp` | (1) `BCMPK4.gs_flat_W`, `BCMPK4.gs_flat_init`; (2) `BCMPK4.flat_own`; (3) `BCMPK4.flat_fwd`; (4) `BCMPK4.flat_bwd`; the value `λ(w c_{2i-1}) = i` is `BCMPK4.lvl_of_last` |
| `thm:flat` | (1) `BCMPK4.gs_flat_transfer`; (2) `BCMPK4.flatMemory`, `BCMPK4.FlatMemory` |
| `thm:sim` | `BCMPK5.binarySimulation`, `BCMPK5.BinarySimulation` |
| `lem:pull` | `BCMPK4.isBorelBranchSet_preimage` |
| `thm:binary` | `BCMPK4.binaryLowerBound_of_sim`, `BCMPK4.BinaryLowerBound` |
| `prop:bound` | `BCMPK4.exists_alt_isLeast`, `BCMPK4.bound_ge`, `BCMPK4.InAlt` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, target, play, branch, game, strategy with memory, consistency, winning) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.Game`, `BCMP.Game.WonBy`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| `def:prio` (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| `def:gs` (the game `G_s`) | `BCMPK2.GsState`, `BCMPK2.GsOwner`, `BCMPK2.GsEdge`, `BCMPK2.GsW3`, `BCMPK2.Gs` |
| `def:reach` (reachable positions) | `BCMPK4.Reach` |
| `def:flat` (the game `G♭_s`) | `BCMPK4.FlatState`, `BCMPK4.FlatOwner`, `BCMPK4.FlatEdge`, `BCMPK4.GsW3`, `BCMPK4.Gflat` |
| Section 4, `λ`, `φ`, `ψ` | `BCMPK4.lvl`, `BCMPK4.flatOf`, `BCMPK4.gsOf` |
| Section 6, the class `G_alt(n)` and "the least size of a memory set" | `BCMPK4.InAlt`, `BCMP.WinsWithMemoryBound`, `BCMP.Game.Wins` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: for every `n ≥ 3` a game of the class on the binary tree with `n` states in which Eve needs exactly `n − 1` memory states | `BCMPK4.exists_alt_isLeast` |
| Section 1, after the quotations: in `G_s` every reachable position with state `p_i` sits at a node ending with `c_{2i-1}`; one Eve state reads the level from the last letter | `BCMPK4.reach_p`, `BCMPK4.FlatEdge`, `BCMPK4.flatEdge_p_request` |
| Section 2, after `def:flat`: the third clause makes every position have an outgoing edge, and applies only at positions that are not reachable | `BCMPK4.Gflat` (its field `BCMP.Arena.total`), `BCMPK4.reach_flat_p` |
| Section 5, first sentence: `G♭_s` lives on the tree with `2s` directions, the class of Definition 18 on `2^*` | `BCMPK4.Gflat` (type `PrioritizedGame (Fin (2 * s)) (FlatState s) 3`), `BCMPK4.BinaryLowerBound` (type `PrioritizedGame Bool Q 3`) |
| Section 6, after `prop:bound`: for `n = 2s + 1`, `s ≥ 1`, `c(2s + 1) ≥ 2s` | `BCMPK4.bound_ge_odd` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| No arena for `s = 0`; no win with an empty memory set | `BCMPK4.no_arena_zero`, `BCMPK4.not_winsWithMemory_empty` |
| `G♭_s` has `W_1` full, `W_2` empty, initial position `(ε, q̂)` | `BCMPK4.gflat_W` |
| Model of the telescope of `Statement` | `BCMPK4.statement_witness` |

Why the binary part belongs to the statement: the class of Definition 18 lives on the binary tree `2^*`, and `G♭_s` lives on the tree
of branching `2s`. The memory bound as a function of the number of states is therefore a statement about binary games, carried by
`BinaryLowerBound`.

## Outside the Lean project

### Cited from the literature
* Definition 1 (p. 3), Definition 18 (p. 14), Conjecture 19 and Remark 20 (p. 15), the sentences of Section 5.3 on games with a finite
  set of child directions and their simulation over the binary tree (pp. 27-28), Proposition 41 with the formal definition of `G_s`
  (pp. 29-30) and Lemma 42 (p. 30) of arXiv:2611.10136v1, quoted in Section 1 of the note and in the docstrings of
  `BCMPK4/Statement.lean` and `BCMPK4/Games.lean`. The game `G_s`, Proposition 41 and Lemma 42 are theirs.
* `thm:gs` is the main theorem (Theorem 5) of the accompanying note on `G_s`, proved in `BCMPK4/K2`; `thm:sim` is Theorem 11 of the
  accompanying note on the binary simulation, proved in `BCMPK4/K5`.

### Reading of the source
* "Not all edges that move to children need to be available" (Definition 1, p. 3) is read as: the edge relation of an arena may depend
  on the node, so the edges of `p` may depend on the last letter of the node (`BCMPK4.FlatEdge`).
* "every position has at least one outgoing edge" (p. 9) is read as the field `BCMP.Arena.total`; `G♭_s` meets it through the
  third clause of `def:flat`, at positions that are not reachable (`BCMPK4.reach_flat_p`).
* "a tree with branching `2 · s`" (p. 29): the game `G_s` and the game `G♭_s` are on the tree with `2s` directions; a prioritized
  Borel game of Definition 18 is on `2^*` with finite `Q`.
* Remark 20 speaks of "one of the players" and all prioritized Borel games with `|Q| ≤ n` and `k` priorities; the class `G_alt(n)` of
  Section 6 is ours: Eve, three priorities, `W_1` full, `W_2` empty.

### Scope
* The next question, stated in Section 6 of the note: a computable `c` such that every game of `G_alt(n)` that Eve wins, she wins
  with at most `c(n)` memory states; `prop:bound` gives `c(n) ≥ n − 1` for `n ≥ 3`.
