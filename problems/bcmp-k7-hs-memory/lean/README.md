# A three-priority game with s+1 states in which Eve needs exactly s+1 memory states

This Lean project accompanies the note "A three-priority game with s+1 states in which Eve needs exactly s+1 memory states"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK7
```

## Modules

* `BCMPK7/Games.lean`: tree-like arenas on `D^*` for a type `D` of directions, strategies with memory, prioritized games
  (Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1, with page references in the docstrings), and Conjectures 2 and 19
  (stated, not asserted).
* `BCMPK7/Statement.lean`: the game `H_s` (`Hs`), `HsMemory`, `BinaryLowerBoundN` and `Statement`, with the sentences of the paper
  they rest on quoted in the docstrings.
* `BCMPK7/Sanity.lean`: the number of states of `H_s`, the edges at `q_i` and into and out of `p`, degenerate data, the case `s = 1`,
  regression guards at `s = 2`, and the model of the telescope of `Statement`.
* `BCMPK7/Edges.lean`: the shape of the edges of `H_s` by the state of their source; fillers, switches and requests.
* `BCMPK7/Borel.lean`: the sets of `H_s` are Borel.
* `BCMPK7/BorelForm.lean`: the formulas of Lemma 6 of the note for `I_j` and `W_3`.
* `BCMPK7/Upper.lean`: the pointer strategy; Eve wins with `s + 1` memory states.
* `BCMPK7/Lower.lean`: configurations, the sets `R_b`, the induction over the levels; Eve does not win with `s` memory states.
* `BCMPK7/Binary.lean`: `hsMemory`, and the binary part of the statement from a binary simulation.
* `BCMPK7/Main.lean`: `main : Statement`.
* `BCMPK7/Bound.lean`: the class `G_alt(n)` and the memory bound `n`.
* `BCMPK7/K2/*.lean`: the Lean modules of the accompanying note on `G_s` that this project needs (namespace `BCMPK2`), with the import
  lines renamed to this project.
* `BCMPK7/K5/*.lean`: the Lean modules of the accompanying note on the binary simulation that `binarySimulation` needs (namespace
  `BCMPK5`), with the import lines renamed to this project.

## Formal scope

Encoding: the directions `c_1, …, c_2s` are `Fin (2 * s)`, with `c_j` the index `j - 1`; the priorities `1, 2, 3` are the labels
`0, 1, 2 : Fin 3` (priority = label + 1); the level `i ∈ {1, …, s}` is the value `i.val + 1` of `i : Fin s`, so `c_{2i-1}` is the
index `2 * i.val`, `c_{2i}` the index `2 * i.val + 1`, and `q_s` is `q ⟨s - 1, _⟩`. `(Hs s hs).W 0`, `W 1`, `W 2` are `W_1`, `W_2`,
`W_3`. "`last(w) = c_{2j-1}`" is `w.getLast?.map Fin.val = some (2 * j.val)`. "Player `pl` wins `G` with memory `M`" is
`BCMP.WinsWithMemory G.toGame pl M`; a memory set `{0, …, s}` is `Fin (s + 1)`; "a finite `M` with `|M| ≤ s`" is a type `M` with
`Fintype M` and `Fintype.card M ≤ s`. In Section 4 of the note, the level `t` is `k.val + 1` for `k : Fin s`; `c →_b c'` is
`BCMPK7.Reach S b c c'` (directions of index below `b`, that is `c_1, …, c_b`); `R_b(c, x)` is `BCMPK7.Rset S b c x`; "reachable" is
`BCMPK7.ReachInit S`; `A_t(u, i, m)` is `BCMPK7.Allows3 S k u i m`; `L(t)` is `BCMPK7.LowerL S k`; `|·|` is `Set.ncard`, and `M` is
finite (`Finite M`) in Lemmas 13 to 15.

`Statement` is `HsMemory ∧ BinaryLowerBoundN`.
* `HsMemory`: for every `s` with `0 < s`, `Fintype.card (HState s) = s + 1`, `(Hs s hs).IsBorel`,
  `WinsWithMemory (Hs s hs).toGame .eve (Fin (s + 1))`, and for every type `M` with `Fintype M` and `Fintype.card M ≤ s`,
  `¬ WinsWithMemory (Hs s hs).toGame .eve M`.
* `BinaryLowerBoundN`: for every `s` with `0 < s` there are a finite type `Q` and a `PrioritizedGame Bool Q 3` with
  `Fintype.card Q = s + 1`, Borel sets, `W 0 = Set.univ`, `W 1 = ∅`, in which Eve wins with `Fin (s + 1)` and with no memory of at
  most `s` elements. With `n = s + 1` this is the bound `n` for every `n ≥ 2`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK7.main`, `BCMPK7.Statement`, `BCMPK7.HsMemory`, `BCMPK7.BinaryLowerBoundN`, `BCMPK7.hsMemory` |
| `lem:hs` | (1) `BCMPK7.card_hState`; (2) `BCMPK7.hEdge_q_label`; (3) `BCMPK7.hEdge_into_p`; (4) `BCMPK7.hEdge_p_request`; (5) `BCMPK7.hs_W` |
| `lem:borel` | `BCMPK7.gsW3_eq_iUnion_even` (the formula for W_3), `BCMPK7.infOften_eq_iInter_iUnion` (the formula for I_j), `BCMPK2.isBorelBranchSet_cylinder`, `BCMPK7.isBorel_gsW3_of_forms`, `BCMPK7.isBorel`; also `BCMPK7.gsW3_eq`, `BCMPK7.isBorel_gsW3`, `BCMPK2.isBorelBranchSet_infOften` |
| `lem:notwo` | `BCMPK7.up_not_max_two` |
| `lem:three` | `BCMPK7.up_w3` |
| `prop:upper` | `BCMPK7.upStrategy_wins`, `BCMPK7.upper` |
| `lem:walk` | `BCMPK7.walk`, `BCMPK7.qEdge` |
| `lem:loop` | `BCMPK2.exists_loop_play` |
| `lem:claim43` | `BCMPK7.claim43` |
| `lem:claim44` | `BCMPK7.claim44` |
| `lem:final` | `BCMPK7.final_play` |
| `lem:induction` | `BCMPK7.lowerL_step`, `BCMPK7.lowerL_all` |
| `prop:lower` | `BCMPK7.lower` |
| `thm:sim` | `BCMPK5.binarySimulation`, `BCMPK5.BinarySimulation` |
| `lem:pull` | `BCMPK7.isBorelBranchSet_preimage` |
| `thm:binary` | `BCMPK7.binaryLowerBoundN_of_sim`, `BCMPK7.BinaryLowerBoundN` |
| `prop:bound` | `BCMPK7.exists_alt_isLeast`, `BCMPK7.bound_ge`, `BCMPK7.InAlt` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, target, play, branch, game, strategy with memory, consistency, winning) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.Game`, `BCMP.Game.WonBy`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| `def:prio` (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| `def:hs` (the game `H_s`; fillers, switches, requests `r_j(w, i)`) | `BCMPK7.HState`, `BCMPK7.HOwner`, `BCMPK7.HEdge`, `BCMPK7.GsW3`, `BCMPK7.Hs`, `BCMPK7.qEdge`, `BCMPK7.reqEdge` |
| Section 3, the pointer strategy | `BCMPK7.upStrategy`, `BCMPK7.upUpdate`, `BCMPK7.upChoose`, `BCMPK7.ptrOf`, `BCMPK7.edge2`, `BCMPK7.edge3`, `BCMPK7.edgeT` |
| Section 4, configuration, step, path, `→_b`, `R_b`, reachable, `A_t`, `L(t)` | `BCMPK7.HCfg`, `BCMPK2.Step`, `BCMPK2.nextCfg`, `BCMPK2.SPath`, `BCMPK7.Reach`, `BCMPK7.Rset`, `BCMPK7.ReachInit`, `BCMPK7.Allows3`, `BCMPK7.LowerL` |
| Section 6, the class `G_alt(n)` and "the least size of a memory set" | `BCMPK7.InAlt`, `BCMP.WinsWithMemoryBound`, `BCMP.Game.Wins` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: for every `n ≥ 2` a game of the class on the binary tree with `n` states in which Eve needs exactly `n` memory states | `BCMPK7.exists_alt_isLeast` |
| Section 1, after the quotations: `H_s` keeps Eve's edges and the winning sets of `G_s`; one Eve state `p` reads the level from the last letter; no `q̂`; every `q_i` may request every level and move down to `q_{i'}`, `i' < i` | `BCMPK7.HState`, `BCMPK7.HEdge`, `BCMPK7.GsW3`, `BCMPK7.hEdge_p_request`, `BCMPK7.hEdge_request_top` |
| Section 2, after `def:hs`: the third clause makes every position have an outgoing edge; it applies at no target of an edge, and the initial state is `q_s` | `BCMPK7.Hs` (its field `BCMP.Arena.total`), `BCMPK7.hEdge_into_p`, `BCMPK7.hs_W` |
| Section 2, after `def:hs`: the case `s = 1` (edges at `q_1`; `W_3` is "`c_2` infinitely often") | `BCMPK7.hEdge_one_q`, `BCMPK7.gsW3_one` |
| Section 2, after `thm:main`: items (1)-(4) from the lemmas and propositions named there | `BCMPK7.hsMemory`, `BCMPK7.main` |
| Section 3, after the pointer strategy: the strategy and `lem:notwo`, `lem:three`, `prop:upper` adapt those of the accompanying note on `G_s` to `H_s` | `BCMPK7.upStrategy`, `BCMPK7.up_not_max_two`, `BCMPK7.up_w3`, `BCMPK7.upStrategy_wins` |
| Section 4, the paragraph after the remark: the roles of `lem:claim43`, `lem:claim44`, `lem:final`; the sets `R_{2t}` at the positions `(u, q_i)`, `i ≤ t`; the passage from level `t` to `t - 1` by Adam's switch in direction `c_1` | `BCMPK7.claim43`, `BCMPK7.claim44`, `BCMPK7.final_play`, `BCMPK7.lowerL_all`, `BCMPK7.lower`, `BCMPK7.Rset`, `BCMPK7.qEdge` |
| Section 5, first sentence: `H_s` lives on the tree with `2s` directions, the class of Definition 18 on `2^*` | `BCMPK7.Hs` (type `PrioritizedGame (Fin (2 * s)) (HState s) 3`), `BCMPK7.BinaryLowerBoundN` (type `PrioritizedGame Bool Q 3`) |
| Section 6, after `prop:bound`: every such `c` has `c(n) ≥ n` for `n ≥ 2` | `BCMPK7.bound_ge` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| No arena for `s = 0`; no win with an empty memory set | `BCMPK7.no_arena_zero`, `BCMPK7.not_winsWithMemory_empty` |
| From every `q_i` the request of level `s` is an edge | `BCMPK7.hEdge_request_top` |
| Model of the telescope of `Statement` | `BCMPK7.statement_witness` |

Why the binary part belongs to the statement: the class of Definition 18 lives on the binary tree `2^*`, and `H_s` lives on the tree
of branching `2s`. The memory bound as a function of the number of states is therefore a statement about binary games, carried by
`BinaryLowerBoundN`.

## Outside the Lean project

### Cited from the literature
* Definition 1 (p. 3), Definition 18 (p. 14), Conjecture 19 and Remark 20 (p. 15), the sentences of Section 5.3 on games with a finite
  set of child directions and their simulation over the binary tree (pp. 27-28), Proposition 41 with the formal definition of `G_s`
  (pp. 29-30) of arXiv:2611.10136v1, quoted in Section 1 of the note and in the docstrings of `BCMPK7/Statement.lean` and
  `BCMPK7/Games.lean`.
* Lemma 42 (p. 30), Claims 43 and 44 (p. 30), the fragment of `G_s` isomorphic to `G_{s-1}` in the proof of Claim 44 (p. 31) and the
  final play (p. 31) of arXiv:2611.10136v1, quoted in the remark of Section 4 of the note. The game `G_s`, Proposition 41, Lemma 42 and
  Claims 43 and 44 are theirs.

### Cited from the accompanying notes
* The pointer strategy of Section 3 is the one of the accompanying note on `G_s`, read on the states of `H_s`; `lem:borel` and its
  formulas are the ones of that note, proved here in `BCMPK7/Borel.lean` and `BCMPK7/BorelForm.lean`.
* `lem:loop` is Lemma 10 of the accompanying note on `G_s`, proved in `BCMPK7/K2`; the level induction inside one game with the sets
  `R_b` is the one of the proof of Lemma 42 in that note.
* `thm:sim` is Theorem 11 of the accompanying note on the binary simulation, proved in `BCMPK7/K5`.
* The last paragraph of Section 6 names the games of the accompanying notes on `G_s` (`2s + 1` states), on `G♭_s` (`s + 2` states)
  and on `H_1` (two states), with their memory sizes as stated in those notes.

### Reading of the source
* That Section 4 of the note follows the scheme of the proof of Lemma 42 of arXiv:2611.10136v1 for the game `H_s`: `lem:claim43`
  has the role of Claim 43, `lem:claim44` that of Claim 44, and `lem:final` that of the final play (remark of Section 4 and the
  paragraph after it).
* "Not all edges that move to children need to be available" (Definition 1, p. 3) is read as: the edge relation of an arena may depend
  on the node, so the edges of `p` may depend on the last letter of the node (`BCMPK7.HEdge`).
* "every position has at least one outgoing edge" (p. 9) is read as the field `BCMP.Arena.total`; `H_s` meets it through the third
  clause of `def:hs`, at positions that are the target of no edge (`BCMPK7.hEdge_into_p`).
* The edges of `p` at a node ending in `c_{2j-1}` (`BCMPK7.hEdge_p_request`) are read as the edges of `p_j` in the quoted definition of
  `G_s` (pp. 29-30): "either emit priority 2 and descend in direction `c_{2i}`, or ... produce priority 3 and descend in direction `c1`;
  in both cases, she enters the state `q_i`". `W_3` (`BCMPK7.GsW3`) is read from "the highest child direction that occurs infinitely
  often is even" (p. 30).
* "a tree with branching `2 · s`" (p. 29): the games `G_s` and `H_s` are on the tree with `2s` directions; a prioritized Borel game of
  Definition 18 is on `2^*` with finite `Q`.
* Remark 20 speaks of "one of the players" and all prioritized Borel games with `|Q| ≤ n` and `k` priorities; the class `G_alt(n)` of
  Section 6 is ours: Eve, three priorities, `W_1` full, `W_2` empty.

### Scope
* The next question, stated in Section 6 of the note: is there a computable `c : ℕ → ℕ` such that, for every `n`, every game of
  `G_alt(n)` that Eve wins, she wins with at most `c(n)` memory states? `prop:bound` gives `c(n) ≥ n` for every such `c` and every
  `n ≥ 2`.
