# Finitely branching prioritized games on the binary tree with the same states, priorities and memory

This Lean project accompanies the note "Finitely branching prioritized games on the binary tree with the same states,
priorities and memory" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK5
```

## Modules

* `BCMPK5/Games.lean`: tree-like arenas on `D^*` for a type `D` of directions, strategies with memory, prioritized
  games (Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1, with page references in the docstrings).
* `BCMPK5/Statement.lean`: `BinarySimulation`, `Prop41Binary` and `Statement := BinarySimulation ∧ Prop41Binary`, with the
  sentences of the paper they formalise quoted in the docstrings.
* `BCMPK5/Code.lean`: block codes of the directions, the decoding of branches and of nodes.
* `BCMPK5/Arena.lean`: the binary game `binGame G K hk` and the block lemma.
* `BCMPK5/BinPlays.lean`: plays of `G` and of the binary game correspond block by block.
* `BCMPK5/Memory.lean`: strategies with memory move between `G` and the binary game with the same memory type.
* `BCMPK5/Main.lean`: `binarySimulation`, `prop41Binary` and `main : Statement`.
* `BCMPK5/Bound.lean`: the block length `max 1 ⌈log₂ |D|⌉`, the class `B_alt(n)` and the memory bound at `2s + 1`.
* `BCMPK5/K2/*.lean`: the Lean modules of the accompanying note on `G_s` (namespace `BCMPK2`), with the import lines
  renamed to this project.
* `BCMPK5/Sanity.lean`: degenerate data, the class carried by the pullback clause, a check that the existential of
  `BinarySimulation` is not met by one fixed game, the instance `s = 0` of `Prop41Binary`, and the model of the telescope.

## Formal scope

Encoding: a game with child directions `C` is a `BCMP.PrioritizedGame D Q k` with `Fintype D`; a prioritized Borel game of
Definition 18 is the case `D = Bool`, with the bit `0` of the note the value `false`. The priorities `1, …, k` are the labels
`Fin k` (priority = label + 1), so `G.W 0` is `W_1` and `G.W 1` is `W_2`. "Player `pl` wins `G` with memory `M`" is
`BCMP.WinsWithMemory G.toGame pl M`. A block code of the note (`b`, `c`, `d_0`) is `BCMPK5.BlockCode D b` (fields `c`, `inj`,
`d0`, `pos`); `enc(u)` is `K.encL u`, `dU(w)` is `K.decU w`, `pt(w)` is `K.partOf w`, `dec` is `BCMPK5.decB K.c K.d0`, `enc(y)`
for a branch is `BCMPK5.encB K.c K.pos y`. The game `bin G` is `BCMPK5.binGame G K hk` (`hk : 0 < k`), its proper edges are
`BCMPK5.BinMain`, the edge `β_r(e)` of the block of `e` is `BCMPK5.binEdge G K hk e r`, the edge of `G` determined by the last
edge of a block is `BCMPK5.toG`, `enc(π)` is `BCMPK5.encPlay G K hk π`, `S^↑` is `BCMPK5.liftS G K hk S` and `S'_↓` is
`BCMPK5.dropS G K hk S'`.

`BinarySimulation` says: for every finite type `D`, every type `Q`, every `k` and every `G : PrioritizedGame D Q k` there are a
game `G' : PrioritizedGame Bool Q k` (same states, same priorities) and a continuous map `dec : 2^ω → D^ω` with
`G'.W i = dec ⁻¹' (G.W i)` for every `i`, such that for both players `pl` and every type `M`,
`WinsWithMemory G.toGame pl M ↔ WinsWithMemory G'.toGame pl M`.

`Prop41Binary` says: for every `s : ℕ` there are a finite type `Q` with `2s + 1` elements and a game
`G : PrioritizedGame Bool Q 3` with Borel sets, `W_1 = 2^ω` and `W_2 = ∅`, which Eve wins with memory `Fin (s + 1)` and with no
finite memory type of at most `s` elements.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK5.main`, `BCMPK5.Statement` |
| `thm:sim` | `BCMPK5.binarySimulation`, `BCMPK5.BinarySimulation` |
| `thm:prop41` | `BCMPK5.prop41Binary`, `BCMPK5.Prop41Binary`, `BCMPK5.prop41Binary_zero` (the case `s = 0`), `BCMPK5.constArena`, `BCMPK5.zeroW`, `BCMPK5.constEve_wins` |
| `thm:gs` | `BCMPK2.main`, `BCMPK2.Statement`, `BCMPK2.card_gsState` |
| `lem:code` | (1) `BCMPK5.nonempty_code_clog`, `BCMPK5.max_one_clog`, `BCMPK5.exists_code`; (2) `BCMPK5.continuous_decB`; (3) `BCMPK5.decB_encB`; (4) `BCMPK5.BlockCode.decU_encL_append`, `BCMPK5.BlockCode.partOf_encL_append` |
| `lem:block` | `BCMPK5.block`, `BCMPK5.toG_binEdge_last` |
| `lem:plays` | (1) `BCMPK5.encPlay_isPlay`; (2) `BCMPK5.exists_play_of_binPlay`; (3) `BCMPK5.branch_encPlay`, `BCMPK5.decB_branch_encPlay`; (4) `BCMPK5.isMaxInfOften_enc`; (5) `BCMPK5.eveWins_encPlay`, `BCMPK5.wonBy_encPlay` |
| `prop:mem` | (1) `BCMPK5.liftS`, `BCMPK5.liftUpdate`, `BCMPK5.candEdge`, `BCMPK5.memory_lift`, `BCMPK5.lift_consistent`; (2) `BCMPK5.dropS`, `BCMPK5.blockFold`, `BCMPK5.dropChoose`, `BCMPK5.memory_drop`, `BCMPK5.drop_consistent`; (3) `BCMPK5.winsWithMemory_bin_iff` |
| `lem:pull` | `BCMPK5.pullback_class`, `BCMPK5.isBorelBranchSet_preimage` |
| `prop:bound` | `BCMPK5.exists_binAlt_isLeast`, `BCMPK5.bound_ge_bin`, `BCMPK5.InBinAlt` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, play, branch, strategy with memory, consistency, winning) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| `def:prio` (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| `def:gs` (the game `G_s`) | `BCMPK2.GsState`, `BCMPK2.GsEdge`, `BCMPK2.GsW3`, `BCMPK2.Gs` |
| `def:code` (block code, `enc`, `dU`, `pt`, `dec`) | `BCMPK5.BlockCode`, `BCMPK5.BlockCode.encL`, `BCMPK5.BlockCode.decU`, `BCMPK5.BlockCode.partOf`, `BCMPK5.decodeBlock`, `BCMPK5.decB`, `BCMPK5.encB` |
| `def:bin` (the game `bin G`) | `BCMPK5.BinMain`, `BCMPK5.binArena`, `BCMPK5.binGame` |
| Section 3, the block `β_r(e)` of an edge | `BCMPK5.binEdge` |
| Section 5, the class `B_alt(n)` | `BCMPK5.InBinAlt` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the remark: in `thm:sim` the binary game has the states `Q` of the given game; in `thm:prop41` it has `2s + 1` states | `BCMPK5.BinarySimulation` (the type `PrioritizedGame Bool Q k`), `BCMPK5.Prop41Binary` (`Fintype.card Q = 2 * s + 1`) |
| Section 3, after `def:bin`: `bin G` has the states `Q` and the priorities `1, …, k` of `G`; a block has `b - 1` intermediate levels | `BCMPK5.binGame` (type `PrioritizedGame Bool Q k`), `BCMPK5.binEdge` (label `0` and state kept for `r + 1 < b`), `BCMPK5.toG_binEdge_last` |
| Section 5, after `prop:bound`: for `s = 1`, `c(3) ≥ 2` | `BCMPK5.bound_ge_bin_three` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| No arena with `k = 0`, no direction, or no state; no win with empty memory | `BCMPK5.isEmpty_prioritizedGame_zero`, `BCMPK5.isEmpty_arena_of_isEmpty_dir`, `BCMPK5.isEmpty_arena_of_isEmpty_states`, `BCMPK5.not_winsWithMemory_of_isEmpty` |
| No single binary game simulates every one-state, one-priority game | `BCMPK5.no_uniform_simulation`, `BCMPK5.constEve_wins`, `BCMPK5.constAdam_not_eve` |
| Model of the telescope of `Statement` | `BCMPK5.statement_witness`, `BCMPK5.fin3Game`, `BCMPK5.prop41_subject_witness` |

Why an existential and not a named construction in `BinarySimulation`: block length, code and decoding are choices of the
proof (`binGame`), and the statement keeps the properties the paper's sentence asserts and a transfer of memory bounds uses. The
existential is not met by a fixed game (`BCMPK5.no_uniform_simulation`), and the pullback clause carries Borelness, `W = 2^ω`
and `W = ∅` to the binary game (`BCMPK5.pullback_class`).

## Outside the Lean project

### Cited from the literature
* Definition 18, Conjecture 19, the sentence of Section 5.3 on the simulation over the binary tree, Proposition 41 with the
  phrases on the game `G_s` and the parenthesis "(Actually, Eve can win using s + 1 memory states.)", and Lemma 42 of
  arXiv:2611.10136v1 (pp. 14, 15, 27-28, 29-30), quoted in Section 1. Definition 18 is formalised in `BCMPK5/Games.lean`,
  the sentence of Section 5.3 as `BCMPK5.BinarySimulation`, Proposition 41 on the binary tree as `BCMPK5.Prop41Binary`.
* The remark of Section 1: two sentences of Section A14 of the file `PAPER-VS-FORMALIZATION.md` among the ancillary files of
  arXiv:2611.10136v1, quoted.
* `def:gs`: the game `G_s` of arXiv:2611.10136v1, p. 29; `thm:gs` is the main theorem of the accompanying note on `G_s`, proved
  in `BCMPK5/K2`.

### Reading of the source
* The simulation sentence of Section 5.3 (p. 28) comes without a proof in the source (one sentence naming the intermediate levels).
  This package proves it, with Proposition 41 on the binary tree; it is a statement of the authors proved here,
  not a case of a question they pose.
* "simulated" in the sentence of Section 5.3 is read by its use, the transfer of memory bounds: the winning sets of the binary
  game are preimages under one continuous decoding, and each player wins both games with the same memory types.
* "adds neither priorities nor states" is read as the same type `Q` and the same `k`.
* `log` in "`⌈log |C|⌉ − 1` intermediate levels" is read as `log₂`; the note's block of `b = max 1 ⌈log₂ |D|⌉` binary edges has
  `b − 1` intermediate levels, `⌈log₂ |D|⌉ − 1` for `|D| ≥ 2` (`BCMPK5.max_one_clog`).
* "a tree with branching `2 · s`" (p. 29): the game of Proposition 41 in the paper is on the tree with `2s` directions; a
  prioritized Borel game of Definition 18 is on `2^*` with finite `Q`.
* The Lean formalisation in the ancillary files of arXiv:2611.10136v1 was read to compare meaning and for the remark of
  Section 1; no code from it was copied.

### Scope
* The next question, stated in Section 5 of the note: a computable `c` such that every game of
  `B_alt(n)` that Eve wins, she wins with at most `c(n)` memory states; `prop:bound` gives
  `c(2s + 1) ≥ s + 1`.
