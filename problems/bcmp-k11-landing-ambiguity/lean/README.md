# bcmp-k11-landing-ambiguity

`BCMPK11.Statement`: Eve's memory bounded by the number of last landings of a winning strategy, and at
most `|Q|` memory states on 3-public games. The statement is ours; the game notions are those of
M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification
over Borel Sets of Branches*, arXiv:2611.10136v1 (Definitions 1, 10 and 18, the strategies with memory of
Section 4.1).

Class: prioritized games with three priorities on a tree `D^*` (finite `D`, finite `Q`), `W_1 = 2^ω`,
`W_2 = ∅`, `W_3` arbitrary, any initial position. Priority 3 is the label `2`.

* `BCMPK11.LandingBound`: for every winning strategy `σ` of Eve and every `c : ℕ`, if at every
  position `u` the σ-histories ending at `u` have at most `c` distinct last landings
  (`landings σ u`, where `lastLanding h` is the target of the last edge of `h` with priority 3, or
  the initial position), then Eve wins with at most `c` memory states.
* `BCMPK11.PublicBound`: every 3-public game of the class that Eve wins (an edge of a history has
  priority 3 iff the node of its target lies in a fixed set `P`), she wins with at most `|Q|`
  memory states.

Modules.

* `BCMPK11/Games.lean`: the game notions of arXiv:2611.10136v1.
* `BCMPK11/K3/`: transducers, the strategies `σ_T`, phantom-drift plays and Lemma Y.1 (`BCMPK3.LemmaY1`,
  proved as `BCMPK3.lemmaY1`), copied from the Lean project of the accompanying note on Theorem R (same
  authors), which is "the note" in the docstrings of these modules.
* `BCMPK11/K8/`: residuals, the residual index and the backward direction of the residual-index theorem
  (`BCMPK8.backward`), copied from the Lean project of the accompanying note on the residual index (same
  authors), which is "the note" in the docstrings of these modules.
* `BCMPK11/Statement.lean`: `lastLanding`, `landings`, `ThreePublic`, `LandingBound`, `PublicBound`,
  `Statement`.
* `BCMPK11/Sanity.lean`: degenerate cases and a model of every hypothesis (`statement_witness`).
* `BCMPK11/Landing.lean`: the landing transducer `landingT` (its run is `lastLanding`), the depth of
  landings, and the absence of phantom-drift plays (`no_drift_landing`).
* `BCMPK11/Main.lean`: `landingBound`, `publicBound`, `main : Statement`.
* `BCMPK11/Consequences.lean`: the arena form (`arenaLandings`, `arenaBound`), where landings lie
  (`landing_below`), the class `G_alt(n)` and Question O1 (`InGalt`, `QuestionO1`, stated and not
  asserted), `publicGalt`, `exists_landings_gt`, `questionO1_of_landings`.

## Build

From this directory, with the pinned toolchain and Mathlib of `lakefile.toml`:

```sh
lake build
```

## Formal scope

Encoding: priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3`; `W_1 = 2^ω` is `G.W 0 = Set.univ`,
`W_2 = ∅` is `G.W 1 = ∅`. "Eve wins with at most `c` memory states" is
`BCMP.WinsWithMemoryBound G.toGame .eve c`. `L(h)` is `lastLanding h`; `Λ_σ(u)` is `landings σ u`; `Λ(u)`
is `arenaLandings A u`; the number of elements `|Λ_σ(u)|` is `Set.encard` in `ℕ∞`. "3-public for `P`" is
`ThreePublic G P`. The transducer `T_L` of the note is `landingT A`; `σ_T` is `BCMPK3.sigmaT σ T`; the
residual index `ι_σ(u)` is `BCMPK8.residualIndex σ u`. `node(v, q)` is `(v, q).1`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:landing` | `BCMPK11.landingBound`, `BCMPK11.LandingBound`, `BCMPK11.main`, `BCMPK11.Statement` |
| `thm:public` | `BCMPK11.publicBound`, `BCMPK11.PublicBound`, `BCMPK11.main`, `BCMPK11.Statement` |
| `cor:arena` | `BCMPK11.arenaBound`, `BCMPK11.arenaLandings`, `BCMPK11.landings_subset_arenaLandings` |
| `cor:galt` | `BCMPK11.publicGalt`, `BCMPK11.InGalt`, `BCMPK11.publicBound_le`, `BCMPK11.winsWithMemoryBound_mono` |
| `prop:below` | `BCMPK11.landing_below`, `BCMPK11.arenaLandings_below`, `BCMPK11.landings_below` |
| `prop:zero` | `BCMPK11.init_mem_landings`, `BCMPK11.not_landing_hyp_zero`, `BCMPK11.isSigmaHistory_nil` |
| `thm:y1` | `BCMPK3.lemmaY1`, `BCMPK3.LemmaY1` |
| `thm:res` | `BCMPK8.backward` |
| `lem:run` | `BCMPK11.landingT`, `BCMPK11.lastLanding_snoc`, `BCMPK11.landingT_run` |
| `lem:depth` | `BCMPK11.label_two_lt_depth`, `BCMPK11.prof2_eq_false_of_ge`, `BCMPK3.endPos_length` |
| `lem:nodrift` | `BCMPK11.no_drift_landing`, `BCMPK11.finite_vanishing`, `BCMPK3.rep_greatest_along`, `BCMPK3.prof2_mono` |
| `lem:reach` | `BCMPK11.hset_nonempty`, `BCMPK11.run_mem_landings`, `BCMPK3.hset_finite`, `BCMPK3.greatest_of_nonempty`, `BCMPK3.snoc_mem` |
| `lem:index` | `BCMPK11.residualIndex_le`, `BCMPK8.residual_toStrategy`, `BCMPK8.memResidual` |
| `lem:win` | `BCMPK11.landing_winning` |
| `lem:pair` | `BCMPK11.public_pair`, `BCMPK3.endPos_node`, `BCMPK3.history_snoc` |
| `lem:pub` | `BCMPK11.landings_public`, `BCMPK11.card_pos` |

Theorem 9 of the note is Theorem 5 (Lemma Y.1) of the accompanying note on Theorem R; Theorem 10 of the note is
Proposition 14 of the accompanying note on the residual index. Both are proved in the copied modules.

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| Section 2, the game notions (position, node, edge, history, play, strategy, σ-history, strategy with memory, winning with at most `c` memory states) | `BCMP.Pos`, `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.endPos`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.Game.Wins`, `BCMP.MemStrategy`, `BCMP.WinsWithMemory`, `BCMP.WinsWithMemoryBound`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.toGame`, `BCMPK3.IsSigmaHistory` |
| `def:landing` (landing, last landing, `Λ_σ(u)`, `Λ(u)`, 3-public) | `BCMPK11.lastLanding`, `BCMPK11.landings`, `BCMPK11.arenaLandings`, `BCMPK11.ThreePublic` |
| `def:sigmaT` (transducer, run, `H_σ(v, m)`, profiles, lexicographic order, key, representative, `σ_T`, `h_n`, phantom-drift play) | `BCMPK3.Transducer`, `BCMPK3.Transducer.run`, `BCMPK3.Hset`, `BCMPK3.prof`, `BCMPK3.LexLt`, `BCMPK3.histKey`, `BCMPK3.IsGreatestKey`, `BCMPK3.rep`, `BCMPK3.fallbackEdge`, `BCMPK3.sigmaTChoose`, `BCMPK3.sigmaT`, `BCMPK3.repAt`, `BCMPK3.IsPhantomDrift` |
| Section 2, the residual index | `BCMPK8.residual`, `BCMPK8.residuals`, `BCMPK8.residualIndex` |
| Section 1 and Section 5, the class `G_alt(n)` and Question O1 (stated, not asserted) | `BCMPK11.InGalt`, `BCMPK11.QuestionO1` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: Theorem 4 of the note gives `c(n) = n` on the 3-public games of `G_alt(n)`; both theorems hold for every finite set of directions, every initial position and every `W_3` | `BCMPK11.publicGalt`, `BCMPK11.main`, `BCMPK11.Statement` |
| Section 2, after `def:landing`: 3-public follows from the same condition on all edges of the arena | `BCMPK11.threePublic_of_edges` |
| Section 2, after `def:landing`: the game with one direction and one state described there is 3-public for no set of nodes | `BCMPK11.twoGame_not_public`, `BCMPK11.twoGame`, `BCMPK11.twoArena` |
| Section 3, after `prop:zero`: in that game, with `W_3` all branches, Eve wins with a strategy that has two last landings at the child of the root and at most two at every position | `BCMPK11.twoSigma`, `BCMPK11.twoSigma_winning`, `BCMPK11.twoGame_landings_two`, `BCMPK11.twoGame_landings_le`, `BCMPK11.altW` |
| Section 3, after `prop:zero`: a 3-public game with one state that Eve wins; the hypotheses of both theorems can be met | `BCMPK11.pubGame`, `BCMPK11.pubGame_threePublic`, `BCMPK11.pubGame_wins`, `BCMPK11.statement_witness` |
| Section 3, after `prop:zero`: a landing above the node of `v_0` enters neither `Λ(u)` nor `Λ_σ(u)` | `BCMPK11.arenaLandings_below`, `BCMPK11.landings_below` |
| Section 4, proof of Theorem 3 of the note: the memory set of `σ_{T_L}` is the set of all positions | `BCMPK11.landingT`, `BCMPK3.sigmaT` |
| Section 5, opening paragraph: more than `c` memory states needed forces more than `c` last landings of every winning strategy at some position; a computable bound on last landings answers Question O1 | `BCMPK11.exists_landings_gt`, `BCMPK11.questionO1_of_landings` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| The models `twoGame` and `pubGame` witness only that the hypotheses can be met | `BCMPK11.statement_witness` |
| Degenerate bound `c = 0`; a game has at least one state | `BCMPK11.not_landing_hyp_zero`, `BCMPK11.card_pos` |

## Outside the Lean project

### Cited from the literature
* Definition 18 (p. 14), the paragraph on the information available to the players, Conjecture 19 and
  Remark 20 (p. 15), and the sentence on strategies with memory of Section 4.1 (pp. 9-10) of
  M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification
  over Borel Sets of Branches*, arXiv:2611.10136v1, quoted in Section 1 of the note; Definition 1, Item 1
  (p. 3) and Definition 10 (p. 9) are used in Section 2 of the note.
* S. Manthe, *Decidability in Borel Monadic Logic*, Dissertation, Universität Bonn, 2026: Definition 3.2.1
  (p. 61, finite memory), the opening sentence of Section 3.4.3, Definition 3.4.12 and the paragraph after
  it, Lemma 3.4.14, the three sentences before Proposition 3.4.8 and Proposition 3.4.8 (p. 69, memory for
  each priority `p` the position of the last occurrence of `p`), Remark 3.4.18 (p. 70) and
  Definition 3.4.3(c) (p. 67, the `p`-maximizing order) of that thesis, quoted in the remark of Section 1 of
  the note. Page numbers are the printed ones.
* Theorem 5 (Lemma Y.1), Definitions 3 and 4 and Lemmas 12, 13 and 14 of the accompanying note on
  Theorem R, and Proposition 14, Definition 2 and Lemma 6 of the accompanying note on the residual index
  (same authors): their Lean modules are copied into `BCMPK11/K3/` and `BCMPK11/K8/` and proved there.

### Reading of arXiv:2611.10136v1
* That Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1 are formalised in `BCMPK11/Games.lean` (as read in the
  items below).
* The class `G_alt(n)` and Question O1 are ours. The classes of Definitions 1 and 18 of arXiv:2611.10136v1 are on the binary tree
  `2^*`; the theorems are proved for every finite set of directions `D`, and the class `G_alt(n)` is the
  case `D = Bool` (`InGalt`).
* Borelness of `W_3` is not used: the theorems hold for every set `W_3`.
* Definition 10 of arXiv:2611.10136v1 allows any initial position; the theorems hold for every initial position, and landings
  are read along histories from it, so a landing at a node above the node of the initial position never
  counts (`landing_below`).
* "uses at most `c_{n,k}` memory states" (Remark 20 of arXiv:2611.10136v1, p. 15) is read as `BCMP.WinsWithMemoryBound`: a finite
  memory set `M` with `|M| ≤ c` and a winning strategy with memory `M`, with memory updates that read the
  edges of both players ("finite state transducers reading the edges in the game", arXiv:2611.10136v1, p. 9).

### Reading of Manthe's thesis
* That the landing transducer `landingT` (`T_L` of Section 4 of the note) keeps the component for priority 3 of the memory of
  Proposition 3.4.8 of S. Manthe, *Decidability in Borel Monadic Logic* (p. 69: "for each priority `p` the position of the
  last occurrence of `p`"), read as the target of the last edge of priority 3, and the initial position before the first one.
* Ours, as stated in the remark of Section 1 of the note: the bound of Theorem 3 of the note by the number of values of that
  component over the σ-histories at a position, for an arbitrary winning strategy, through Theorem 5 (Lemma Y.1) of the
  accompanying note on Theorem R; the memory of Section 4.1 of arXiv:2611.10136v1; the bound `|Q|` on 3-public games, with no
  hypothesis on external or internal games.

### Scope
* Not 3-public games: Theorem 3 of the note bounds the memory by the number of last landings of a winning strategy;
  the next question is a computable bound `c(n)` on that number for some winning strategy in every game of
  `G_alt(n)` that Eve wins (`questionO1_of_landings`).
* 3-public games: is there, for every `n`, a 3-public game of `G_alt(n)` that Eve wins with `n` memory
  states and not with `n - 1`? A negative answer is an upper bound below `n` for all of them.
