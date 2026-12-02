# Chromatic memory bounds for prioritized Borel games

This standalone Lean project accompanies the note by SOTA PROJECT.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In the
directory containing `lakefile.toml`, run

```sh
lake build
```

First-time setup requires network access for the Lean 4.33.1 toolchain and the
dependencies pinned in `lake-manifest.json`. The Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`. Running
`lake exe cache get` before the build can speed it up by downloading available
precompiled Mathlib files. The modules are `BorelVisibility` and
`BorelVisibility.Bitwise`.

## Statements

All declarations are in the `BorelVisibility` namespace.

- code_correct_iff proves the one-shot zero-error coloring criterion.
- everywhere_spoiler and winning_controller_iff_colorable prove
  Theorem 1's round-game statements for arbitrary public-history
  dependent deterministic controllers.
- graph_memory_iff_chromatic_le, graphRelation_fiber_bound,
  pairwise_ambiguity_memory and function_memory_iff_fiber_bound
  prove the exact thresholds and Corollary 2.
- legalEdge_is_child, controller_branch_legal and legal_path_decodes
  verify the binary child-edge representation and its correspondence
  with compatible rounds.
- priorityTwoAtChild_iff, block_objective_iff and
  measurable_echo_branch_set verify the address priority, branch
  objective and Borel condition.
- winning_controller_iff_chromatic_le states the threshold for the general
  conflict graph directly. measurable_address_report_stream checks the
  measurability of every stream of finite-address reports.
- full_address_positional_win proves that the positional echo wins
  on every legal infinite path following that move.

The module `BorelVisibility.Bitwise` verifies the following results.

- `winning_bitController_onItsPaths_iff_chromatic_le` gives the exact
  memory threshold for bitwise controllers legal along their own paths.
- `BitController.legalOnItsPaths_iff_treeMoves` and
  `BitController.followsBranch_against_each_opponent` relate those
  controllers to legal plays of the arena.
- `measurable_restricted_report_stream` checks measurability of the
  specified report stream. `BitController.chooseFromReport_eq_requestAt`
  identifies the echo decision from the public report and current state.
- `completedFullAddressBit_legal` and `completedFullAddressBit_wins`
  verify legality of the positional choice on the completed tree and
  its winning condition on every path from the root that follows it.

| Note | Lean declarations |
| --- | --- |
| Theorem 1: k states suffice exactly when G_R is k-colorable; Adam's everywhere counterstrategy | `code_correct_iff`, `winning_controller_of_code`, `failed_store_has_bad_input`, `everywhere_spoiler`, `winning_controller_iff_colorable`, `winning_controller_iff_chromatic_le` |
| Section 2: reduction between bitwise and round controllers on the binary-tree arena | `BitController.toRound`, `Controller.toBits_toRound`, `BitController.followsBlocks_iff_round_play`, `BitController.wins_iff_round_wins`, `BitController.legalize_wins_iff`, `winning_bitController_onItsPaths_iff_chromatic_le` |
| Section 2: priorities from the completed address, branch objective and Borel sets | `priorityTwoAtChild_iff`, `completed_path_iff_legal`, `block_objective_iff`, `encoded_block_objective_iff`, `measurable_echo_branch_set`, `measurable_restricted_report_stream` |
| Section 2: the full-address positional Eve wins | `positional_echo_wins`, `full_address_positional_win`, `completedFullAddressBit_legal`, `completedFullAddressBit_wins` |
| Corollary 2: function relations and graphs realized with ambiguity at most two | `function_memory_iff_fiber_bound`, `conflictGraph_graphRelation`, `graphRelation_fiber_bound`, `graph_memory_iff_chromatic_le`, `pairwise_ambiguity_memory` |

## Outside the Lean project

### Reading of the source

- In the setting of Bojańczyk, Casares, Manthe and Parys a strategy sees the current position; in this arena a position is a node of the binary tree, the finite word of bits played so far, called the address. Their Example 22 is the copying game with one state per node and two priorities; the present arena keeps both, determines the priority by the address, and restricts Eve's choices to a fixed part of the address together with a finite memory. Conjectures 2 and 19 of Bojańczyk, Casares, Manthe and Parys concern strategies that see the full address (first paragraph).
- The coding step is Witsenhausen's one-shot zero-error side-information criterion as presented in Briët, Buhrman, Laurent, Piovesan and Scarpa, Section 1.1, and G_R is a characteristic graph in their sense (proofs of Theorem 1 and Corollary 2).
- The arena has |Q| = 1 in Definition 1 of Bojańczyk, Casares, Manthe and Parys, and its branch condition uses the maximum recurring priority rule of their Definition 18 (Section 2).
- Proposition 24 of Bojańczyk, Casares, Manthe and Parys bounds two-priority memory with the full address; their Proposition 40 gives arbitrarily large memory with a growing number of priorities; Casares relates graph coloring to memory whose updates read edge colors and whose decisions retain the position; Conjectures 2 and 19 of Bojańczyk, Casares, Manthe and Parys use the full address (paragraph after Corollary 2).

### Scope

- The controller model: k mutable states, deterministic, input received once before the observation, public history of triples (o, e, j); the bitwise interface excludes the full address, Adam's legal-edge sets and all edge priorities (Section 1 and Section 2).
- Here the arena keeps two priorities and the observation restriction also governs decisions (paragraph after Corollary 2).

