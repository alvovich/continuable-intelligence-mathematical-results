# Eve needs exactly s+1 memory states in the three-priority game G_s

This Lean project accompanies the note "Eve needs exactly s+1 memory states in the three-priority game G_s"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK2
```

## Formal scope

Encoding: the directions `c_1, …, c_2s` are `Fin (2 * s)`, with `c_j` the index `j - 1`; the priorities `1, 2, 3` are the labels
`0, 1, 2 : Fin 3` (priority = label + 1), so "priority 3" of the note is the label `2`; the level `i ∈ {1, …, s}` of the note is
the value `i.val + 1` of `i : Fin s`, so `C_t` of the note is the set of indices below `2 * t`. `(Gs s hs).W 0`, `W 1`, `W 2` are `W_1`, `W_2`,
`W_3`. A strategy with memory `M` is `BCMP.MemStrategy`; "Eve wins with memory `M`" is `BCMP.WinsWithMemory (Gs s hs).toGame .eve M`.
`Statement` says: for every `s` with `0 < s`, `(Gs s hs).IsBorel`, `WinsWithMemory (Gs s hs).toGame .eve (Fin (s + 1))`, and, for every type
`M` with `Fintype M` and `Fintype.card M ≤ s`, `¬ WinsWithMemory (Gs s hs).toGame .eve M`. In Section 5 of the note, `R_b(c, u)` is
`Rset S b c u`, `c →_b c'` is `Reach S b c c'`, "reachable" is `ReachInit S`, `A_i(u, m)` is `Allows3 S i u m`, `L(t)` is `LowerL S t`, and
the request `r_i(u)` is `reqEdge hs u i`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK2.main`, `BCMPK2.Statement` |
| `lem:borel` | `BCMPK2.gsW3_eq_iUnion_even` (the formula for W_3), `BCMPK2.infOften_eq_iInter_iUnion` (the formula for I_j), `BCMPK2.isBorelBranchSet_cylinder`, `BCMPK2.isBorel_gsW3_of_forms`, `BCMPK2.isBorel`; also `BCMPK2.gsW3_eq`, `BCMPK2.isBorel_gsW3`, `BCMPK2.isBorelBranchSet_infOften` |
| `lem:notwo` | `BCMPK2.up_not_max_two`, `BCMPK2.up_p_step`, `BCMPK2.up_other_step` |
| `lem:three` | `BCMPK2.up_w3`, `BCMPK2.up_p_step`, `BCMPK2.up_other_step`, `BCMPK2.edge_tgt_p` |
| `prop:upper` | `BCMPK2.upStrategy`, `BCMPK2.upUpdate`, `BCMPK2.upChoose`, `BCMPK2.upStrategy_wins`, `BCMPK2.upper` |
| `lem:loop` | `BCMPK2.Step`, `BCMPK2.nextCfg`, `BCMPK2.SPath`, `BCMPK2.LoopSt`, `BCMPK2.loopStep`, `BCMPK2.exists_loop_play` |
| `lem:claim43` | `BCMPK2.claim43` |
| `lem:final` | `BCMPK2.final_play` |
| `lem:induction` | `BCMPK2.lowerL_zero`, `BCMPK2.lowerL_succ`, `BCMPK2.lowerL_all` |
| `prop:lower` | `BCMPK2.lower` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, play, branch) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch` |
| `def:memory` (strategy, consistency, strategy with memory, winning) | `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| `def:prio` (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| `def:gs` (the game `G_s`) | `BCMPK2.GsState`, `BCMPK2.GsOwner`, `BCMPK2.GsEdge`, `BCMPK2.GsW3`, `BCMPK2.Gs` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, the edges of `G_s` | `BCMPK2.edge_hat`, `BCMPK2.edge_p`, `BCMPK2.edge_q`, `BCMPK2.edge_label_ne_zero`, `BCMPK2.branch_eq` |
| Section 5, configurations, steps, paths, `R_b`, reachability, `A_i`, `L(t)`, the request `r_i(u)` | `BCMPK2.GCfg`, `BCMPK2.Step`, `BCMPK2.SPath`, `BCMPK2.Reach`, `BCMPK2.Rset`, `BCMPK2.ReachInit`, `BCMPK2.Allows3`, `BCMPK2.LowerL`, `BCMPK2.reqEdge` |
| Section 5, Adam's walk from `(u, q_i)` along a nonempty word over `C_i` to `(uv, q̂)` | `BCMPK2.walk`, `BCMPK2.qEdge`, `BCMPK2.qEdgeStay` |
| Section 1, Conjecture 19 (stated, not asserted) | `BCMP.Conjecture19` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 2, after `def:gs`: `G_s` has `2s + 1` states; for `s = 1` its tree has the two directions `c_1, c_2` | `BCMPK2.card_gsState`, `BCMPK2.Gs` (directions `Fin (2 * s)`) |
| Section 3, after `thm:main`: the least size of a memory set with which Eve wins `G_s` is `s + 1` | `BCMPK2.isLeast_memoryBound`, `BCMP.WinsWithMemoryBound` |
| Section 5, after `prop:lower`: `prop:lower` is Lemma 42 for every memory of at most `s` states | `BCMPK2.lower` |
| Remark of Section 5, last sentence: the induction runs over the level `t ≤ s` inside `G_s` and counts the memory states reached at `(u, q̂)` from one configuration along the directions of `C_t` | `BCMPK2.LowerL`, `BCMPK2.Rset`, `BCMPK2.lowerL_zero`, `BCMPK2.lowerL_succ`, `BCMPK2.lowerL_all` |
| Section 6: the class `G_alt(k, n)` | `BCMPK2.InGaltDir` (directions `Fin k`) |
| Section 6: `G_s` lies in `G_alt(2s, 2s + 1)` | `BCMPK2.gs_inGaltDir` |
| Section 6: every `c` with the memory property for `G_alt(2s, n)`, `n ∈ ℕ`, satisfies `c(2s + 1) ≥ s + 1`; for `s = 1`, `c(3) ≥ 2` | `BCMPK2.gs_eve_wins`, `BCMPK2.bound_ge`, `BCMPK2.bound_ge_two_dirs` |

## Outside the Lean project

### Cited from the literature
* Definitions 1 and 18, Conjecture 19, Proposition 41, the description and the formal definition of the game `G_s`, the parenthesis
  "(Actually, Eve can win using s + 1 memory states.)" and Lemma 42 of arXiv:2611.10136v1 (pp. 3, 14, 15, 29, 30), quoted in Section 1.
  Definitions 1, 10 and 18 are formalised in `BCMPK2/Games.lean`, `G_s` in `BCMPK2/Statement.lean`, Conjecture 19 is stated there as
  `BCMP.Conjecture19`, and Lemma 42 is proved as `BCMPK2.lower`.
* The remark of Section 1: the paper's proof of Lemma 42 by induction on `s` through a
  copy of `G_{s-1}`; the simulation of `C`-branching games on the binary tree (p. 28); and the content of the ancillary Lean files of
  arXiv:2611.10136v1 (Lemma 42 following the paper's induction, Eve's win with one bit per level, `2^s` states, and the transfer of both
  bounds to a binary encoding with more states).
* The remark of Section 5: the paper's choice function `f : w_1 C^* → M` (p. 30) and its induction hypothesis applied to the fragment
  of `G_s` without the directions `c_{2s-1}`, `c_{2s}`, a game isomorphic to `G_{s-1}` (p. 31), quoted; the note's side of that remark
  is in the table above.
* Section 6, "The binary tree": the simulation on the binary tree is the one quoted in the remark of Section 1 (p. 28).

### Reading of the source
* The parenthesis "(Actually, Eve can win using s+1 memory states.)" of p. 29 comes without a proof in the source; Lemma 42 (p. 30) is
  proved there. This package proves both in Lean; each is a statement of the authors proved here, not a case of
  a question they pose.
* The Lean formalisation in the ancillary files of arXiv:2611.10136v1 was read to compare the notions of arena, play, strategy, memory and
  Borel set, and for the remark of Section 1; no code from it was copied.

### Scope
* The next questions, stated in "Further questions": the memory Eve needs in the simulation of `G_s` on the binary tree quoted in
  the remark of Section 1, and a computable `c` with the memory property for the classes `G_alt(2, n)`.
