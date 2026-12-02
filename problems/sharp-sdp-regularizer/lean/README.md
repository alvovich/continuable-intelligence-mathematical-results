# The sharp factor for the SDP regularizer

This Lean project accompanies [the mathematical note](../sharp-sdp-regularizer.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `SharpSDPRegularizer.lean`.

## Formal scope

- `Dominates` and `Block` state the two matrix constraints as inequalities
  of quadratic forms. `Block` uses the sign-reversed auxiliary coordinate.
  `leastSquares_attains`, `block_iff` and `reduced_optimal` prove the objective
  reduction for all nonnegative weights, including singular blocks.
- `residual_at_optimum` proves the one-sided perturbation using a minimum
  on a compact residual sublevel. `feasible_target` identifies the target
  with that of a jointly feasible state. `factor_two` proves the error bound
  for every weighted minimizer at every attained optimum of the original SDP.
- `scalar_sdp_optimum`, `sharp_examples` and `no_smaller_factor` give an
  explicit family attaining the scalar SDP optimum with exact local error
  and minimax radius, and refute every universal factor below two.
  `sharp_ratio_at_sdp_optimum` gives the exact ratio at the same strictly
  feasible scalar instance and attained optimum.
- `scalar_dominates_iff`, `scalar_minimum` and `scalar_objective` give the
  first constraint u = C + d ≥ 1 and the closed forms m(c,d) = C d y²/u and
  J(c,d) = u + (A² − 1)C²/u of the scalar family, with C = c/A²;
  `scalar_weighted_minimizer` gives the weighted minimizer d y/u.
  `scalar_optimal_weights_unique` proves that the optimum in the weights is
  unique: every feasible triple with optimal block objective has c = 0, d = 1
  and t = y² (Section 1.1).
- `sdp_attains_of_strict` proves attainment for strictly feasible data.
  `plane_fiber`, `plane_positive_radius` and `plane_nonattainment` establish
  the fiber, positive radius and unattained infimum in the plane example.
- `minimizers_same_features` and `minimizers_same_target` prove the midpoint
  identity c‖P(x−w)‖² = d‖L(x−w)‖² = 0 for two minimizers of a weighted cost
  and, under domination, Qx = Qw (proof of Theorem 1, second paragraph).

## Outside the Lean project

### Reading of the source
- In Theorem 2 and (12) of Foucart and Liao, P, L and Q are read as the model map, the observation composed with the uncertainty map, and the target map, with the datum composed with the same uncertainty map; their Section 5, Question 4 takes L = Λ and equal tolerances, and the full-recovery case takes Q = I (Section 1, first paragraph).
- For Q = I, (12) is the relaxed Chebyshev-center program of Beck and Eldar, Corollary 3.2; under strict feasibility Eldar, Beck and Teboulle, Proposition IV.2, place that estimate in the feasible set, giving the factor two; Foucart, Liao and Veldt, Theorem 4, obtain factor two for a selector that balances normalized residuals (paragraph after Theorem 1).

### Scope
- Theorem 1 gives a direct proof for arbitrary linear targets, including singular weighted operators and feasible boundary data, whenever (12) has an optimizer (paragraph after Theorem 1).

### Argued in the note
- If both constraints can be made strict individually and the common feasible set has no jointly strict point, then every x in K saturates both constraints, the two gradients are nonzero and negatively proportional, positive weights make x the unique minimizer of the weighted cost, J = 0 is attained and K = {x} (Section 1.2, second paragraph).
- Positive tolerances and surjective L give the two individual strict points, so every feasible datum gives attainment in that setting (Section 1.2, second paragraph, last sentence).
