# Finite-horizon bounds under joint 1-domination

This Lean project accompanies [the mathematical note](../dominated-competitive-spectral-radius.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `DominatedMatrixGames.lean`.

## Formal scope

| Statement | Lean declaration |
| --- | --- |
| Ordered finite-horizon recursion and approximate pure policies | value, minPolicy_exists, maxPolicy_exists |
| Split-payoff value and the one-sided enclosure | value_append_add, WordPayoff.rate_enclosure |
| Repeat policies with incomplete blocks and uniform guarantees | WordPayoff.repeatMin_bound, WordPayoff.repeatMax_bound, WordPayoff.uniform_guarantees |
| Generated infinite plays and both strategy values | playPrefix_follows, WordPayoff.infinite_values |
| Chronological transposition and quasi-multiplicativity | transpose_reverse_norm, ProductControl.prod_lower |
| Log estimate for a single replaced factor and telescoping | ProductControl.one_factor, ProductControl.replace_words |
| Comparison of paired ordered games | paired_value_abs_le, paired_rate_abs_le |
| Compact Hausdorff matching and a nearby rate interval | compact_matches, ActionSets.log_rate_hausdorff, ActionSets.nearby_rate_enclosure |
| Attained norm bounds and the Hausdorff estimate for the unlogged radius | ProductControl.exists_of_compact_growth, ProductControl.logDefect_eq, ProductControl.replacementScale_eq, ActionSets.radius_hausdorff |
| Section 2, common compact thickening, action-set neighborhoods, invariant multicone and growth estimate from joint 1-domination | ActionSets.roundProducts_compact, ActionSets.exists_compact_invertible_round_thickening, ActionSets.exists_action_neighborhood_round_thickening, exists_strict_cone_of_attraction, exists_productControl_of_strict_cone, exists_thickening_productControl_of_jointOneDomination |
| Section 2, the round distance estimate, the join bounds and the linear bound on word scores | round_dist_le, ProductControl.log_norm_upper, ProductControl.log_norm_lower, ProductControl.log_prod_bound, value_add_const |
| Section 3, context lower bound and the log rate below the log of the maximum norm | ProductControl.context_lower, ActionSets.mean_le_logMax, ActionSets.rate_le_logMax |

The declarations above are in the DominatedMatrixGames namespace.
The matrix theorems take ProductControl as a hypothesis. It records an
invariant multicone, its uniform growth estimate, and bounds on the norms
of the invertible factors. exists_thickening_productControl_of_jointOneDomination
constructs it from 1-domination on a common compact thickening.

## Main verification

`competitive_matrix_products_under_jointOneDomination` starts with the
singular-value gap for all round words. It constructs the compact
thickening and invariant growth and derives the rate, strategy and
two-game Hausdorff conclusions on the same inputs.

## Outside the Lean project

### Cited from the literature
- The invariant multicone and its constant κ for the thickening, Bochi and Morris, Definition 1.1 and Lemma 2.3 (Section 2, first paragraph); `exists_thickening_productControl_of_jointOneDomination` proves the step used.

### Reading of the source
- Uniform value of the log norm game on compact invertible action sets already follows from Akian, Gaubert and Marchesini, Theorem 18 and Corollary 20 (Section 1, first paragraph).
- The domination hypothesis is the one raised in Akian, Gaubert, Marchesini and Morris, Section VI (Section 1, first paragraph).
- The closed thickening of K_0 is the one used in the derivation of Theorem 2 of Bochi and Morris (Section 2, first paragraph).
