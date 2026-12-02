# Nearest-neighbor projection for the competitive spectral radius

This Lean project accompanies [the mathematical note](../projected-competitive-spectral-radius.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `ProjectedShapley.lean`.

## Formal scope

The entry point is ProjectedShapley.lean. The modules use the namespace
ProjectedShapley.

| Result | Lean declarations |
|---|---|
| Ordered finite min–max, comparison and translation | orderedValue_mono, orderedValue_shift, shapley_monotone, shapley_shift |
| Directional projection errors and horizon comparison | projection_residual, iterate_comparison, finite_horizon_bracket, directional_finite_horizon, metric_finite_horizon |
| Residual interval | posterior_interval, matrix_posterior_interval |
| Positive row products and normalization | positive_mul, normalizedRow, mass_vecMul_mul |
| Directed Funk and Hilbert estimates with actual finite oscillation | hilbert_abs_bound, oscillation_le, matrix_finite_horizon, matrix_hilbert_bound |
| Positive two-state example with log 136 and log 129 | witness_interval_invariant, witness_rounds_to_self, witness_exact_slopes, witness_no_scalar_eigenpair |
| Fixed matrix and arbitrarily fine grids with distinct exact slopes | hilbert_fin_two, fineNext_invariant, fine_grid_exists, fine_grid_fixed, arbitrarily_fine_no_scalar_eigenpair |
| Section 1, rewards of the chronological row product, the escape-rate payoff and the directed additive eigenfunction | rawProduct_eq_normalized, wordValue_normalized, coneFunk_chronological, escape_value_tendsto, exists_directed_additive_eigenfunction, proper_cone_additive_eigenfunction, proper_cone_finite_escape_rate |
| Section 1, compact action sets and finite action nets | orderedValue_action_net_error, compact_game_rate_of_finite_brackets, proper_cone_compact_action_rate |
| Section 1, successor scan, table and sweep counts and the horizon for precision ε | scanNearest_correct, cacheSuccessors_exact_counts, sweepCandidates_count, grid_precision_of_horizon |
| Section 2, the two gains on fine grids tend to log 16 | fineReward_zero, fineReward_continuous, fineReward_strictMono |

`proper_cone_finite_escape_rate` derives the continuous additive
eigenfunction from the original proper-cone hypotheses and matches
its rate to the literal chronological Funk payoff. The nearest-grid
bounds use the directed distance and actual finite oscillation.

`proper_cone_compact_action_rate` proves the compact-action comparison
under the Thompson metric. `cacheSuccessors_exact_counts` and
`sweepCandidates_count` verify the successor-table and sweep counts.

## Outside the Lean project

### Reading of the source
- The setting is Assumption IV.1 of Akian, Gaubert, Marchesini and Morris; ρ is the log growth rate per pair of moves, as in their eigenproblem; both payoffs give the same log rate as in Akian, Gaubert and Marchesini, Section 5 (Section 1, first paragraph).
- The comparison is the monotone, additively homogeneous comparison of Section II.D and Theorem IV.8 of Akian, Gaubert, Marchesini and Morris; the action-net error is their Corollary III.2 (proof of Theorem 1; paragraph after it).
- Full interpolation as in their Remark IV.2 evaluates N values per successor at each sweep (Section 1, last paragraph).

### Scope
- The counts concern exact table operations; the next question is a runtime comparison for the population benchmark (Section 1, last paragraph).
- The obstruction on fine grids is to existence of the scalar eigenvalue, and the finite-horizon error estimate continues to apply (Section 2, last paragraph).
