# Exact one-bit memory gap for three-position tracking

This Lean project accompanies [the note](../three-position-memory.pdf) by SOTA PROJECT on
the beacon–odometry example of Kutay, Eryilmaz, and Shroff
([arXiv:2611.03414v1](https://arxiv.org/abs/2611.03414v1), Definition 1 and Appendix C).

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
precompiled Mathlib files. The entry point is `ThreePositionMemory.lean`.

## Statements

| Lean declaration | Statement in the note |
|---|---|
| `ThreePositionMemory.cleanTransition_eq` | Exact update of the binary memory channel on clean odometry. |
| `ThreePositionMemory.clean_contraction` | Its oscillation contracts by at most a factor of 2/3. |
| `ThreePositionMemory.cleanSuccess_le`, `cleanSuccess_attained` | The best clean-stage guess succeeds with (1 + oscillation)/3. |
| `ThreePositionMemory.optimal_transition`, `history_attaining`, `stage_eq_bitScore` | The stated deterministic controller realizes equality and the sharp run scores. |
| `ThreePositionMemory.recordedMass_factor`, `full_optimal_value` | The literal observation law gives a point or uniform posterior, and full-history decoding attains its benchmark. |
| `ThreePositionMemory.exact_gap` | The corresponding gap when the full-history policy uses observation traces. |
| `ThreePositionMemory.fullActionTraceMass_factor` | The joint trace with past actions, including the initial action, factors into a scalar weight and the observation-only posterior. |
| `ThreePositionMemory.fullActionOptimal_value` | A decoder attains the full-history benchmark among randomized policies that can use all past actions. |
| `ThreePositionMemory.exact_gap_with_past_actions` | Both optima in Theorem 1 are attained, and their exact difference has the stated closed form. |
| `ThreePositionMemory.benchmark_sub_optimal_no_erasures` | Simplified formula at zero erasure probability. |
| `ThreePositionMemory.excess_over_countingBound` | Exact improvement over the source counting bound in Appendix C, Proposition 3. |
| `ThreePositionMemory.cyclic_difference`, `oscillation_le_one`, `run_success_le`, `optimal_run_success` | The three shifted pairs give total absolute difference 2·osc(a); every channel has oscillation at most 1; at the kth clean odometry step of a run every one-bit controller succeeds with at most [1 + (2/3)^(k−1)]/3, and the stated controller attains it. |
| `ThreePositionMemory.erased_channel_constant`, `stage_erased_eq`, `constant_cleanTransition`, `constant_cleanSuccess` | Erasure makes the one-bit channel constant with success 1/3, and clean odometry preserves constancy. |
| `ThreePositionMemory.optimal`, `optimal_initialChannel`, `optimal_initialSuccess` | The one-bit optimum is achieved by a deterministic time-independent controller starting from the channel (1, 0, 0). |
| `ThreePositionMemory.NeitherDividesNorCovers`, `three_smallest_one_bit` | K = 3 is the least number of positions that a one-bit memory alphabet of size 2 neither divides nor covers (first paragraph). |

The model permits time-dependent randomized action and action-dependent
write kernels. The full-history class permits the initial action and
all subsequent past actions in addition to the observations. The walk
and sensor law are exogenous. Neither class observes realized rewards.
The formal parameter intervals also include the endpoints q = 0, q = 1,
p = 1, and discount 0. The note uses the source's parameter intervals.

## Outside the Lean project

### Reading of the source
- The model, the one-bit class and the full-history class are the beacon–odometry example of Kutay, Eryilmaz and Shroff, Definition 1 and Appendix C, at K = 3, m = 1 and B = 1 (first paragraph and paragraph "Model").
- The counting bound of Kutay, Eryilmaz and Shroff, Appendix C, Proposition 3, equation (22), charges 1/3 at every contributing stage (paragraph "Discounted gap").

### Scope
- A one-state controller can leave one bit value unused (paragraph "Model").
- Neither controller observes the realized reward; observing a reward of 1 after an erased-stage guess would reveal the hidden position (paragraphs "Model" and "Full history and erasure").
- The excess over the counting bound is the cost of propagating one bit across successive increments (paragraph "Discounted gap", last sentence).
