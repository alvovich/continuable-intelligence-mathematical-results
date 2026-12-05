# Function composition by multi-layer state space models

This Lean project accompanies the note "Function composition by multi-layer state space models" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SSMComposition.lean`. The definitions and the first four statements are in
`SSMComposition/Statement.lean`, the other two in `SSMComposition/RandomStatement.lean` and
`SSMComposition/CoinStatement.lean`.

## Formal scope

`SSM L d m` is the generalized multi-layer SSM of arXiv:2604.14501, Definition 1, for one input length;
`Solves` uses a decoder that does not depend on the instance. `HasPrecision` bounds the entries of the
composed affine maps of all time intervals (exact arithmetic), `HasFullPrecision` also the matrices
`B`, the states and the layer outputs. `composition N K` is the task with `K` functions on `[N]`,
`booleanComposition N k` the task with `k` functions and a Boolean last table. `SolvesWithProbability`
(a probability space, random decoder) is used for the lower bound, `HasRandomDiagonal` (a finite
family with the uniform law, fixed decoder) for the construction.

| Note | Lean declarations |
| --- | --- |
| `thm:width` | `SSMComposition.main_width`, `SSMComposition.width_upper`, `SSMComposition.gap_upper` |
| `thm:square` | `SSMComposition.main_square`, `SSMComposition.square_lower`, `SSMComposition.square_upper` |
| `thm:depth` | `SSMComposition.main_depth`, `SSMComposition.main_diagonal`, `SSMComposition.diagonal_lower`, `SSMComposition.diagonal_upper` |
| `thm:random` | `SSMComposition.main_randomized`, `SSMComposition.randomized_core` |
| `thm:coin` | `SSMComposition.main_randomness`, `SSMComposition.coin_upper`, `SSMComposition.deterministic_lower`, `SSMComposition.diagonal_gap`, `SSMComposition.unbounded_gap` |
| `thm:family` | `SSMComposition.family_statement`, `SSMComposition.family_lower`, `SSMComposition.family_upper`, `SSMComposition.family_no_uniform_constant`, `SSMComposition.depth_collapse` |
| `lem:dep` | `SSMComposition.SSM.blockSummary_congr`, `SSMComposition.SSM.output_congr`, `SSMComposition.SSM.state_congr` |
| `lem:adv` | `SSMComposition.Adversary.exists_confusion`, `SSMComposition.Adversary.two_pow_bad_mul_card_le`, `SSMComposition.Adversary.exists_popular`, `SSMComposition.Adversary.Stage.step` |
| `lem:ent` | `SSMComposition.Entropy.sum_divergence_le`, `SSMComposition.Entropy.sum_min_le_of_const`, `SSMComposition.Entropy.expect_le`, `SSMComposition.Entropy.expect_defect` |
| `lem:pot` | `SSMComposition.Potential.success_le`, `SSMComposition.Potential.potential` |
| `lem:reg` | `SSMComposition.gap_upper`, `SSMComposition.Registers.token_enc`, `SSMComposition.Registers.orbit_enc`, `SSMComposition.Registers.read_enc` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the model, precision, tasks | `SSMComposition.SSM`, `SSMComposition.SSM.segment`, `SSMComposition.HasPrecision`, `SSMComposition.HasFullPrecision`, `SSMComposition.Solves`, `SSMComposition.composition`, `SSMComposition.booleanComposition` |
| Section 1, randomised models | `SSMComposition.SolvesWithProbability`, `SSMComposition.SolvesRandomly`, `SSMComposition.HasRandomDiagonal` |
| Section 1, K = L - 1 with d = 1 | `SSMComposition.pipeline_upper` |
| Section 2, the number of summaries | `SSMComposition.exists_summaries`, `SSMComposition.exists_diagonal_summaries` |
| Section 3, the bounds from the adversary | `SSMComposition.lower_composition` |
| Section 4, averaging over instances | `SSMComposition.exists_average`, `SSMComposition.average_success_le` |
| Section 5, machines and pipelines | `SSMComposition.Machine.exists_ssm`, `SSMComposition.Pipeline.exists_ssm` |
| Section 5, the hit and its probability | `SSMComposition.Coin.answer_of_hit`, `SSMComposition.Coin.card_no_hit_le`, `SSMComposition.Coin.two_thirds` |
| One family, lower bound at every fixed depth | `SSMComposition.family`, `SSMComposition.boolean_lower`, `SSMComposition.family_lower`, `SSMComposition.family_upper`, `SSMComposition.family_statement` |
| As many layers as tokens: d = 1, the constant depends on the depth | `SSMComposition.depth_collapse`, `SSMComposition.Solves.answer_congr`, `SSMComposition.family_collapse`, `SSMComposition.family_no_uniform_constant` |

Not claimed in Lean:

* the remark of the note, and any statement about the literature;
* rounding, bounds on the width `m` of the layer outputs, realizability by particular architectures;
* randomised lower bounds for the Boolean task, shift-structured and low-rank transitions;
* optimality of the bounds.
