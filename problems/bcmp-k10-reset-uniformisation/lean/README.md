# bcmp-k10-reset-uniformisation

`BCMPK10.Statement`: reset at top-priority edges. For finite types of directions `D` and states `Q`, every `k : ℕ`, every prioritized game `G` with `k + 1` priorities on a tree-like arena (Definition 18 of arXiv:2611.10136v1, with any sets `W i`), every player `pl`, every memory type `M` and every strategy with memory `S` of `pl` (Section 4.1 of arXiv:2611.10136v1) that wins `G`, there is a map `μ` from positions to memory states such that `resetAt S μ` wins `G`. The strategy `resetAt S μ` has the same memory type, initial memory state and choice as `S`; after an edge `e` of top priority its memory is `μ (target e)`, after any other edge it is updated as in `S`. The statement is ours.

* `BCMPK10/Games.lean`: the game notions of arXiv:2611.10136v1 (Definitions 1, 10 and 18, strategies with memory of Section 4.1).
* `BCMPK10/Statement.lean`: `resetAt`, `Statement`.
* `BCMPK10/Basic.lean`: histories along plays (`hist_succ`, `endPos_hist_succ`, `src_eq_endPos`, `hist_isHistory`), the node of the end of a history (`endPos_node`, `map_dir_eq_of_endPos`), `branch_congr`; σ-histories of any player (`IsSigmaHistory`, `isSigmaHistory_nil`, `isSigmaHistory_snoc`, `isSigmaHistory_take`); finiteness of the histories of one length and of those ending at one position (`histories_finite`, `histories_endPos_finite`); profiles `prof` and their order (`lexLt_iff`, `prof_le_snoc`, `prof_lt_snoc`).
* `BCMPK10/LexLimit.lean`: lexicographically nondecreasing sequences in `ℕ → Bool` converge pointwise (`lex_limit`), with infinitely many `true` in the limit when they increase strictly infinitely often (`infinite_true_of_frequently_lt`).
* `BCMPK10/Konig.lean`: Kőnig's lemma over σ-histories (`konig_play`).
* `BCMPK10/Reset.lean`: the winner depends on the branch and the maximal priority seen infinitely often (`wonBy_congr`); the top profile `topProf`, the set `Htop S y`, the lexicographically greatest element `rhoLand S y`, the reset map `muLand S`; along a play of `resetAt S (muLand S)` the σ-histories `repAt` of `S` and their invariant (`repAt_inv`); `repAt S π n ++ [π n]` is a σ-history and lies in `Htop` at a top edge (`repAt_snoc_isSigmaHistory`, `repAt_snoc_mem_Htop`); the top profile increases strictly at every top edge (`topProf_lt_succ`); the top label seen infinitely often is the maximal one (`isMaxInfOften_top`); a play of `S` on the same branch with the same eventual labels (`exists_play_of_finite_top`) or with infinitely many top edges (`exists_play_of_infinite_top`); `reset_wins`.
* `BCMPK10/Main.lean`: `main : Statement`.
* `BCMPK10/Consequences.lean`: the witness `muLand S` (`muLand_wins`), the nonempty sets at top edges (`Htop_nonempty_of_top`) and the values of `muLand S` that are never read (`reset_memory_eq_of_agree`, `consistent_of_agree`); the last top edge and the suffix (`topSplit`, `landing`, `suf`, `topSplit_none`, `topSplit_some`, `topSplit_append_cons`); the memory of `resetAt S μ` (`reset_memory_some`, `reset_memory_none`) and its moves as a function of the landing and the suffix (`reset_move_congr`); strategies that reset at top edges (`ResetsAtTop`, `exists_resetsAtTop`, `winsWithMemoryBound_resetsAtTop`); the class `G_alt(n)` (`InGalt`, `galt_resetsAtTop`, `galt_resetsAtTop_bound`); the question of a computable memory bound on `G_alt(n)`, stated and not asserted (`QuestionO1`), and its form with such strategies (`questionO1_iff_resetsAtTop`).
* `BCMPK10/Sanity.lean`: `resetAt` changes only the update at top edges (`resetAt_update_top`, `resetAt_update_of_ne`); one priority: after a nonempty history the memory of `resetAt S μ` is `μ` of the end position (`resetAt_memory_one`); a model of every hypothesis for each player (`loopGame`, `loopMem_winning`, `loopPlay_isPlay`, `loopPlay_consistent`, `loopPlay_consistent_reset`, `statement_witness`); not every map works (`resetAt_not_winning`); the facts named in the docstrings of the game module (`BCMP.exists_infOften`, `BCMP.exists_unique_isMaxInfOften`, `BCMP.Arena.IsPlay.src_eq_endPos`).

## Build

From this directory, with the pinned toolchain and Mathlib of `lakefile.toml`:

```sh
lake build
```

## Formal scope

Encoding. The note's number of priorities `k ≥ 1` is `k + 1` in Lean (`k : ℕ`), and the note's top priority `k` is the label
`Fin.last k` of `Fin (k + 1)` (the label `i` is the priority `i.val + 1`). `S_μ` is `resetAt S μ`; "`σ_S` is winning" is
`G.toGame.IsWinning S.toStrategy`; the memory `δ^*(m_0, h)` is `S.memory h`; `σ_S(h)` is `S.toStrategy.move h _`. The top profile
`prof(h)` is `topProf h` (`prof (Fin.last k) h`); `≤_lex` is the order of `toLex` on `ℕ → Bool`. `H_top(y)` is `Htop S y`; `ρ_S(y)` is
`rhoLand S y`; `μ_S(y)` is `muLand S y`; the representatives `r_n` of Lemma 14 are `repAt S π n`. `L(h)` is `landing h`, with `⊥` the
value `none`; `suf(h)` is `suf h`; "`L(h) = y`" in Proposition 7 is `(topSplit h).1 = some e` with `y = e.target` (`landing h` is
`(topSplit h).1.map Arena.Edge.target`). "`S` resets at top edges" is `ResetsAtTop S`. "Wins with memory `M`" is `WinsWithMemory`;
"wins with at most `c` memory states" is `WinsWithMemoryBound`. `G_alt(n)` is `InGalt n G` for `G : PrioritizedGame Bool Q 3`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK10.main`, `BCMPK10.Statement`, `BCMPK10.resetAt` |
| `thm:witness` | `BCMPK10.muLand_wins`, `BCMPK10.reset_wins` |
| `prop:residual` | `BCMPK10.reset_memory_some`, `BCMPK10.reset_memory_none`, `BCMPK10.reset_move_congr`, `BCMPK10.reset_state_congr`, `BCMPK10.foldl_reset_of_noTop`, `BCMPK10.endPos_snoc`, `BCMPK10.endPos_append_cons`, `BCMPK10.endPos_append_congr`, `BCMPK10.choose_congr`, `BCMPK10.topSplit_none`, `BCMPK10.topSplit_some`, `BCMPK10.topSplit_append_cons`, `BCMPK10.topSplit_of_noTop` |
| `cor:uniform` | `BCMPK10.exists_resetsAtTop`, `BCMPK10.winsWithMemoryBound_resetsAtTop`, `BCMPK10.resetAt_resetsAtTop` |
| `cor:galt` | `BCMPK10.galt_resetsAtTop`, `BCMPK10.galt_resetsAtTop_bound`, `BCMPK10.InGalt` |
| `prop:one` | `BCMPK10.resetAt_memory_one`, `BCMPK10.resetAt_update_top` |
| `prop:notevery` | `BCMPK10.resetAt_not_winning`, `BCMPK10.twoArena`, `BCMPK10.twoGame`, `BCMPK10.twoMem`, `BCMPK10.twoMem_winning`, `BCMPK10.twoMem_memory`, `BCMPK10.twoPlay`, `BCMPK10.twoPlay_isPlay`, `BCMPK10.twoPlay_consistent`, `BCMPK10.branch_eq_dir` |
| `lem:finite` | `BCMPK10.endPos_node`, `BCMPK10.map_dir_eq_of_endPos`, `BCMPK10.edges_from_finite`, `BCMPK10.histories_finite`, `BCMPK10.histories_endPos_finite`, `BCMPK10.Htop_finite`, `BCMPK10.rhoLand_spec` |
| `lem:prof` | `BCMPK10.lexLt_iff`, `BCMPK10.prof_le_snoc`, `BCMPK10.prof_lt_snoc`, `BCMPK10.prof_of_ge`, `BCMPK10.prof_of_lt` |
| `lem:inv` | `BCMPK10.repAt`, `BCMPK10.repAt_succ_top`, `BCMPK10.repAt_succ_of_ne`, `BCMPK10.repAt_inv`, `BCMPK10.repAt_snoc_isSigmaHistory`, `BCMPK10.repAt_snoc_mem_Htop`, `BCMPK10.snoc_isSigmaHistory`, `BCMPK10.repAt_length`, `BCMPK10.repAt_map_dir`, `BCMPK10.repAt_dir`, `BCMPK10.Htop_nonempty_of_top`, `BCMPK10.isSigmaHistory_snoc`, `BCMPK10.isSigmaHistory_nil` |
| `lem:strict` | `BCMPK10.topProf_lt_succ`, `BCMPK10.topProf_le_succ` |
| `lem:lexlim` | `BCMPK10.lex_limit`, `BCMPK10.infinite_true_of_frequently_lt` |
| `lem:konig` | `BCMPK10.konig_play`, `BCMPK10.KGood`, `BCMPK10.kgood_take`, `BCMPK10.isSigmaHistory_take` |
| `lem:fin` | `BCMPK10.exists_play_of_finite_top`, `BCMPK10.repAt_get_of_ge` |
| `lem:inf` | `BCMPK10.exists_play_of_infinite_top` |
| `lem:winner` | `BCMPK10.wonBy_congr`, `BCMPK10.isMaxInfOften_top`, `BCMPK10.isMaxInfOften_congr`, `BCMPK10.infOften_congr`, `BCMPK10.isMaxInfOften_of_eventually_le`, `BCMPK10.IsMaxInfOften.unique`, `BCMPK10.branch_congr` |
| `prop:o1` | `BCMPK10.questionO1_iff_resetsAtTop`, `BCMPK10.QuestionO1`, `BCMPK10.InGalt` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:game` (position, tree-like arena, edge, target, end position, history, play, prefix, branch, strategy, consistency, σ-history, strategy with memory, memory after `h`, `σ_S`, prioritized game, winner, winning) | `BCMP.Pos`, `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.endPos`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Arena.hist`, `BCMP.Arena.branch`, `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMPK10.IsSigmaHistory`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.toGame`, `BCMP.IsMaxInfOften`, `BCMP.Game.WonBy`, `BCMP.Game.IsWinning` |
| `def:reset` | `BCMPK10.resetAt`, `BCMPK10.resetAt_init`, `BCMPK10.resetAt_update_top`, `BCMPK10.resetAt_update_of_ne` |
| `def:land` (top profile, lexicographic order, `H_top(y)`, `ρ_S(y)`, `μ_S(y)`) | `BCMPK10.prof`, `BCMPK10.topProf`, `BCMPK10.Htop`, `BCMPK10.IsLexGreatest`, `BCMPK10.rhoLand`, `BCMPK10.muLand` |
| `def:split` (`L(h)`, `suf(h)`, resetting at top edges) | `BCMPK10.topSplit`, `BCMPK10.landing`, `BCMPK10.suf`, `BCMPK10.ResetsAtTop` |
| Section 3, the class `G_alt(n)`; Section 5, Question O1 (stated, not asserted) | `BCMPK10.InGalt`, `BCMP.PrioritizedGame.IsBorel`, `BCMPK10.QuestionO1`, `BCMP.Game.Wins`, `BCMP.WinsWithMemory`, `BCMP.WinsWithMemoryBound` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: the normal form for both players and arbitrary `W_i`, with the same memory set, initial memory state and choice, still winning; after a history the changed strategy depends only on the landing and the suffix; a memory bound may be sought among such strategies | `BCMPK10.Statement`, `BCMPK10.main`, `BCMPK10.muLand_wins`, `BCMPK10.resetAt_init`, `BCMPK10.resetAt_update_top`, `BCMPK10.resetAt_update_of_ne`, `BCMPK10.reset_move_congr`, `BCMPK10.winsWithMemoryBound_resetsAtTop`, `BCMPK10.questionO1_iff_resetsAtTop` |
| Section 2, after `def:land`: `μ_S` is defined at every position and `S_{μ_S}` resets at every top edge | `BCMPK10.muLand`, `BCMPK10.resetAt_resetsAtTop`, `BCMPK10.resetAt_update_top` |
| Section 2, after `def:land`: a variant that keeps `δ` when `H_top(y)` is empty is not needed; at every top edge of a play consistent with `S_{μ_S}` the set `H_top` of its target is nonempty | `BCMPK10.Htop_nonempty_of_top`, `BCMPK10.muLand_wins` |
| Section 2, after `def:land`: the value of `μ_S` at the other positions is never read; precisely, a map `μ` that agrees with `μ_S` wherever `H_top(y)` is nonempty gives the same memories along every play consistent with `S_{μ_S}`, and the play is consistent with `S_μ`; `δ_μ` reads `μ` only at targets of top edges | `BCMPK10.reset_memory_eq_of_agree`, `BCMPK10.consistent_of_agree`, `BCMPK10.resetAt_update_top`, `BCMPK10.resetAt_update_of_ne` |
| Section 4, remark: Proposition 10 has the form of Proposition 23 of arXiv:2611.10136v1 | `BCMPK10.resetAt_memory_one` |
| Section 5, after `prop:o1`: Theorem 5 keeps the memory set; the next question in words; between two edges of priority 3 the memory is updated by `δ` | `BCMPK10.Statement`, `BCMPK10.questionO1_iff_resetsAtTop`, `BCMPK10.reset_memory_some` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| Model of every hypothesis, for each player: the chain game on `Unit^*` won by `pl`, a play consistent with the memoryless strategy and with every reset of it | `BCMPK10.loopArena`, `BCMPK10.loopGame`, `BCMPK10.loopMem`, `BCMPK10.loopMem_winning`, `BCMPK10.loopPlay`, `BCMPK10.loopPlay_isPlay`, `BCMPK10.loopPlay_consistent`, `BCMPK10.loopPlay_consistent_reset` |
| Satisfiability formula of `Statement` | `BCMPK10.statement_witness` |
| Facts named in the docstrings of the game module: a value occurs infinitely often; the maximal value seen infinitely often exists and is unique; along a play edge `n` starts where the history of length `n` ends | `BCMP.exists_infOften`, `BCMP.exists_unique_isMaxInfOften`, `BCMP.Arena.hist_succ`, `BCMP.Arena.endPos_hist_succ`, `BCMP.Arena.IsPlay.src_eq_endPos` |

## Outside the Lean project

### Cited from the literature
* Definition 10 (p. 9), the sentences on strategies and strategies with memory of Section 4.1 (pp. 9-10), Conjecture 19 and Remark 20
  (p. 15) of M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of
  Branches*, arXiv:2611.10136v1, quoted in Section 1 of the note; Definition 1, Item 1 (p. 3) is used in Section 2 of the note, and
  Definition 18 (p. 14) in Sections 1 to 3 and in the proof of Lemma 20.
* Proposition 23 (p. 16), Proposition 24 (p. 17) and Case (3) of the proof of Proposition 24 (pp. 18-19) of arXiv:2611.10136v1, quoted
  in the remark of Section 4 of the note: the histories of lexicographically maximal profile, their monotone convergence, the strict
  improvement infinitely often and Kőnig's lemma on the branch.
* S. Manthe, *Decidability in Borel Monadic Logic*, Dissertation, Universität Bonn, 2026 (hdl:20.500.11811/14650): Definition 3.4.3(c)
  (p. 67, the `p`-maximizing order), the proof of Proposition 3.4.1 (p. 68, "`h_{n+1} ≤_p h_n` and whenever `p` occurs in the actual
  play, then `h_{n+1} <_p h_n`"), Definitions 3.4.5 and 3.4.7 and Proposition 3.4.6 (p. 68, external games in rounds), the sentence on
  p. 69 ending "it might require infinite memory to remember when the last internal game started", and Proposition 3.4.8 (p. 69), quoted
  in the remark of Section 4 of the note.
* Kőnig's lemma from Mathlib: `exists_seq_forall_proj_of_forall_finite` (`Mathlib/Order/KonigLemma.lean`), library use in
  `BCMPK10.konig_play`.

### Reading of arXiv:2611.10136v1
* That Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1 are formalised in `BCMPK10/Games.lean` (Definitions 10
  and 18 and Section 4.1 as read in the items below).
* That Lemmas 15, 16 and 19 of the note (`BCMPK10.topProf_lt_succ`, `BCMPK10.lex_limit`,
  `BCMPK10.infinite_true_of_frequently_lt`, `BCMPK10.exists_play_of_infinite_top`) use the mechanism of Case (3) of the proof of
  Proposition 24 of arXiv:2611.10136v1 (pp. 18-19): the chosen history extended by the next move is a candidate for the next
  choice, so the profiles do not decrease, and they increase strictly at a top edge (Lemma 15); they converge to a limit with
  infinitely many occurrences of the top priority (Lemma 16); Kőnig's lemma gives a play on the same branch (Lemma 19). In that proof a history is
  chosen at every position at which the memory says "yes", by the profile of both priorities; in the note it is chosen only at a
  top edge, by the top profile (remark of Section 4 of the note).
* Definition 10 of arXiv:2611.10136v1 speaks of "a directed graph `(V, Λ, E)`"; the games here are on tree-like arenas (positions
  `D^* × Q`, every edge goes to a child, Definition 1, Item 1 of arXiv:2611.10136v1), with finite `D` and `Q`; the binary tree of
  Definitions 1 and 18 of arXiv:2611.10136v1 is `D = Bool`.
* "a strategy for Eve (for Adam, the concept is defined symmetrically) with memory `M`" (Section 4.1 of arXiv:2611.10136v1, pp. 9-10) is
  read as `BCMP.MemStrategy` for either player, with an update that reads complete edges of both players; the reset reads the target
  of the edge.
* "a strategy that wins against every strategy of the opponent" (Section 4.1 of arXiv:2611.10136v1, p. 9) is read as
  `BCMP.Game.IsWinning`: every play from the initial position consistent with the strategy is won.
* Definition 18 of arXiv:2611.10136v1 asks for Borel sets `W_1, …, W_k`; the theorem holds for arbitrary sets, so no condition on `W`
  is imposed in `Statement`; `G_alt(n)` keeps the Borel condition (`BCMP.PrioritizedGame.IsBorel` in `BCMPK10.InGalt`).
* "uses at most `c_{n,k}` memory states" (Remark 20 of arXiv:2611.10136v1, p. 15) is read as `BCMP.WinsWithMemoryBound`.

### Reading of Manthe's thesis
* That Lemmas 15, 16 and 19 of the note also use the mechanism of the proof of Proposition 3.4.1 of S. Manthe, *Decidability in
  Borel Monadic Logic* (p. 68: "`h_{n+1} ≤_p h_n` and whenever `p` occurs in the actual play, then `h_{n+1} <_p h_n`", and the
  limit of the profiles). In that proof the play on the same branch is the limit of the chosen histories (p. 67), and Remark 3.4.4
  (p. 68) puts Kőnig's lemma in place of the tie-break; Lemma 19 of the note uses Kőnig's lemma.
* That `BCMPK10.rhoLand` (`ρ_S` of Definition 3 of the note) chooses by the lexicographic order of Definition 3.4.3(c) of the thesis
  (p. 67): the `p`-maximizing order puts first the histories of lexicographically greatest `p`-profile, and `ρ_S(y)` has the
  greatest top profile in `H_top(y)`.

### Scope
* The next question, stated in Section 5 of the note: is there a computable `c : ℕ → ℕ` such that, for every `n`, every game of
  `G_alt(n)` that Eve wins, she wins with at most `c(n)` memory states? Proposition 21 of the note gives its equivalent form with
  strategies whose memory after every edge of priority 3 is a function of the target of that edge.
