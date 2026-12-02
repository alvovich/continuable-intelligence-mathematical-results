# The affine gap for coupled point samples

This Lean project accompanies [the mathematical note](../affine-recovery-gap.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `CoupledAffineRecovery.lean`.

## Formal scope

| Note | Lean declarations |
| --- | --- |
| Cube embedding and linear maps | dot_le_l1, dot_phase, walsh_embed, quotient_embed, sub_eq_embed_of_equal |
| Exact affine bound on the cube | extension_test_mean, affine_residual_lower, affine_residual_attains |
| Moment computation and dimension bound | second_moment, fourth_moment, constantValue_lower |
| Compact convex coupled point-sample model | component_card, sample_card, compact_componentModel, convex_componentModel, continuous_components, model_iff, observe_lift, predict_lift |
| Correspondence of risks in both decoder classes | same_affine_bounds, same_unrestricted_bounds |
| Zero-sum model | affine_exact, unrestricted_lower, unrestricted_upper, risk_ratio_lower |
| Pair map J and difference map P: PJ = I, J an ℓ1-isometry, P an ℓ1-contraction | pair_l1, diff_l1, diff_pair, pair_sum |
| Transfers of cube and sample decoders, preserving affinity | push_bound, pull_bound, push_affine, pull_affine |
| Unrestricted risk on the cube: 1 ≤ R* ≤ 2 | cubeBound_one, fiber_bound, exists_cubeBound_two |
| Bounds \|(Hz)_i\| ≤ 1 and \|(T_i z)(x)\| ≤ d + 1 on B | walsh_coordinate_bound, quotient_bound, componentMap_bound |
| Probability-vector model | simplexModel_iff, simplex_nonneg, compact_simplexComponentModel, convex_simplexComponentModel, simplex_affine_exact, simplex_unrestricted_lower, simplex_unrestricted_upper, simplex_risk_ratio_eq, simplex_risk_ratio_lower |

A bound means that every admissible input incurs loss at most that bound.
Taking the infimum of the achievable bounds gives the minimax risk.
The unrestricted upper bound chooses a feasible representative in each
attained observation fiber.

## Outside the Lean project

### Cited from the literature

- Proposition 13 of Foucart's paper gives the matching order O(√N) (Section 1.2, end of the transfer paragraph).

### Reading of the source

- Section 5 of Foucart's paper asks whether the ratio for the coupled point-sample model can be bounded independently of dimension (first paragraph).
- The cube constant c_d is the classical ℓ1^d projection constant of Grünbaum, Theorem 3 and Section 4; the coupled realization places this extension obstruction into Foucart's point-sample model (Section 1.1, end of the affine-risk paragraph).
- The constructed family is exactly model (6) of Foucart's paper with one function-valued constraint and one common set of sample points (Section 1.2, first paragraph).

### Scope

- Risk of a decoder, and R_aff, R* as infimal risks over affine and arbitrary decoders (first paragraph).
