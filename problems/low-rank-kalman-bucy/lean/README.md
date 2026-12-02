# Exact tracking and error in low-rank Kalman-Bucy filtering

This Lean project accompanies [the mathematical note](../low-rank-kalman-bucy.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `LowRankFiltering.lean`.

## Formal scope

The entry point is `LowRankFiltering.lean`. The declarations are in the
`LowRankFiltering` namespace.

| Statement in the note | Lean declarations |
| --- | --- |
| Covariance excess, mixed Riccati error, and error under the implemented drift | `covariance_excess`, `mixed_riccati_error`, `approximate_drift_riccati_error` |
| Lifted residual expansion | `lifted_residual` |
| Section 2, paragraph after (5): W = 0 when ε = 1; in the example W = 0 for every ε, and the noise terms U G_U G_Uᵀ Uᵀ and G Gᵀ differ | `liftedDefect_eq_zero_of_oja_one`, `witness_liftedDefect_eq_zero`, `witnessReducedInput_eq_one`, `witness_noise_terms_differ` |
| Periodic plant, exact eigenframe, Oja vector fields, and reduced Riccati equation | `plant_periodic`, `eigenbasis_det`, `plant_eigenbasis`, `dominant_oja_rhs`, `dominant_transpose_oja_rhs`, `reduced_riccati` |
| Proof of Theorem 1, first paragraph: the right eigenframe T(t)L and the left eigenframe T(t)L^{-T} diagonalize A(t) and A(t)ᵀ, have constant Gram matrices LᵀL and L^{-1}L^{-T}, the frames and their inverses have uniformly bounded derivatives, and the pulled-back leading unit frames are ±e₁ | `plant_transpose_leftEigenframe`, `rightEigenframe_inverse`, `leftEigenframe_inverse`, `rightEigenframe_gram`, `leftEigenframe_gram`, `rightEigenframe_derivative`, `leftEigenframe_derivative`, `rightEigenframeInv_derivative`, `leftEigenframeInv_derivative`, `eigenframes_bounded_derivatives`, `rightEigenframe_pulled_back_leading`, `leftEigenframe_pulled_back_leading` |
| Plant derivative and the two derivative determinants | `plant_derivative_zero`, `observability_jet_det`, `controllability_jet_det` |
| Rotating adjoint transport and actual directional variance | `mode_transport`, `mode_variance_derivative`, `mode_variance_at_zero`, `mode_variance_lower` |
| First crossing and the small root of the scalar majorant | `residual_barrier`, `residual_root_bound` |
| Exact scalar solution and its rank-one lift | `reduced_solution_derivative`, `reduced_solution_bounds`, `lifted_rank_one`, `lifted_opNorm_bound` |
| Operator-norm divergence for the deterministic covariance and inhomogeneous Lyapunov transport | `covariance_opNorm_lower`, `lyapunov_variation_of_constants` |
| Section 1, the actual error covariance of the implemented gain from the Gaussian and Brownian inputs | `actual_implementedCovariance_eq_convolution`, `mildLinearError_covariance`, `stochasticErrorAt_covariance`, `covarianceConvolution_derivative` |
| Theorem 1, exact tracking of both Oja frames for every ε > 0 | `rankOneOja_constant_unique`, `rightOja_remains_dominant`, `leftOja_remains_dominant` |
| Theorem 1, uniform complete observability and controllability | `analytic_feature_identically_zero`, `uniform_observation_windows`, `uniform_control_windows`, `uniform_observabilityGramian`, `uniform_controllabilityGramian` |
| Theorem 1, divergence of the actual error covariance and boundedness of the optimal covariance through the trailing estimator | `stochastic_witness_actual_divergence`, `trailingEstimator_error`, `uniform_trailingEstimator_error`, `optimalError_minimal`, `uniform_optimalCovariance`, `stochastic_witness_optimalCovariance_bounded` |
| Section 2, the optimal covariance satisfies the Riccati equation | `actual_conditionalCovariance_eq_Riccati` |
| Section 2, positivity of the covariance excess and the gap ‖E(t)‖ ≥ e^{2t} − sup ‖P‖ in the example | `covariance_excess_positive_and_norm`, `witness_covariance_gap_from_bounds` |
| Proposition 2, both bounds from the original drift and residual data | `residual_exact_norm_bound`, `exact_actual_filtering_certificate` |

The stochastic proofs build the Wiener integral from the actual Brownian
variables and derive the covariance of the implemented gain. They
establish the observed-path conditional covariance and its Riccati
equation. The same project verifies the uniformly observable and
controllable witness, its causal estimator and divergent error, and
the stated finite-horizon residual bounds.

## Outside the Lean project

### Cited from the literature
- The Riccati equation of the optimal covariance, Kalman and Bucy (Section 2, first paragraph); `actual_conditionalCovariance_eq_Riccati` proves it for the model of the note.

### Reading of the source
- The model, the rank-one filter and its reduced coefficients are those of Ohki, Section 4; the right and left leading eigenlines of the example satisfy the spectral gap and frame conditions of Ohki, Theorem 3 (Section 1; proof of Theorem 1).
- Koskela and Mena use a mixed Riccati error equation, Lemma 5.1; Kirsten and Simoncini derive a quadratic residual bound with the same smaller-root form, Proposition 5.3; Proposition 2 uses the implemented gain in the transition hypothesis, includes the initial discrepancy and bounds the actual covariance excess (Section 3, first paragraph).
- Tranninger et al., Theorem 4.3, base low-dimensional observer design on instability of the evolution; the rotating-block mechanism is that of Josić and Rosenbaum, Section 3; the example addresses the accuracy question of Ohki, Section 5 (Section 3, second paragraph).

### Scope
- The transition bound of Proposition 2 is a hypothesis to be verified for the chosen gain (Section 3, first paragraph).
