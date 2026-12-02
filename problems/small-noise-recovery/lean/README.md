# Recovery at arbitrarily small positive noise

This Lean project accompanies [the mathematical note](../small-noise-recovery.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `SmallNoiseRecovery.lean`; it imports
`SmallNoiseRecovery/Basic.lean`, `SmallNoiseRecovery/Dimensions.lean` and
`SmallNoiseRecovery/Euclidean.lean`.

## Formal scope

| Declaration in SmallNoiseRecovery | Verified statement |
|---|---|
| observe_surjective, observe_lift, target_linear, normSq_target, target_surjective | The observation and lifted axes have the prescribed coordinates. The target is linear and onto, with the prescribed diagonal quadratic form. |
| lowerFeasible_iff, lower_unique, first_selected | The zero-report program reduces to two inequalities in the weights. Both minima have unique positive weights. The maximizing direction is uniquely the first. |
| regularizer_unique | The constrained quadratic objectives have the stated unique minimizers at these weights. |
| directionFeasible_iff, selected_program_exact, off_diagonal_gap | The paper's constraints match the directional squared losses. The two minima at the fixed first decoder are attained and differ by 3η²/4. |
| selected_worst_case | The first decoder has exact attained squared worst-case error 1 + 5η²/4 over the full noise ball. |
| optimal_linear, optimal_bound, optimal_fiber_witness, every_decoder_bound | The proposed map is linear and achieves the bound 1 + η²/2. Opposite admissible states at report zero give a lower bound for every decoder. |
| target_minimax_exact, optimal_worst_case | The least uniform squared-error bound over all target-space decoders is 1 + η²/2. The explicit linear decoder attains it and its worst case is attained. |
| small_noise_failure_and_recovery | The source programs, strict comparisons, and minimax assertion in one statement for 0 < η < 1. |
| shrinkage, noise_sq_bound, opposite_loss_identity, minimax_exact | The identity x² + (a−1)s² − a(x − t(x+s))² = ((a−1)/a)(x+s)² for a ≥ 1, the bound e₁² + e₂² ≤ η² on the ℓ1 noise ball, the mean of the two squared errors at report zero, and the least uniform bound 1 + η²/2 in state coordinates (proof of Proposition 2). |
| observeLinear, augmentedObserve, model_ker, finrank_augmented, augmentedObserve_surjective, finrank_zeroReport | The model operator R = I_H has zero kernel; the augmented space H × ℝ has dimension five and the zero-report subspace ker((h, θ) ↦ Λh) has dimension three (Section 1.1). |
| EuclidFeasible, euclidFeasible_iff, euclidFeasible_iff_lower, euclid_weight_unique | The weight constraints of the Euclidean-noise program c‖f‖² + d‖Λf‖² ≥ ‖Qf‖² are c ≥ 1, d ≥ 0 and c + d ≥ 3/2; the unique minimizer of c + η²d is (1, 1/2), with value 1 + η²/2 (last paragraph of Section 1). |
| euclidDecoder, euclidDecoder_linear, EuclidNoise, EuclidBounds, euclidDecoder_loss_bound, euclid_bound, euclid_witness, euclid_worst_case, euclid_minimax_exact | The linear decoder Q(y₁/3, y₂/3, 0, 0) has squared error at most 1 + η²/2 over the Euclidean noise ball, attained by the zero-report witness; no decoder does better there. |
| noise_subset_euclid, euclid_bound_l1, euclid_worst_case_l1 | The ℓ1 noise ball lies in the Euclidean ball, so the bound applies to it, and the same zero-report witness is feasible there. |

The proof uses exact inequalities over real coordinates.
Like the other decoders, `euclidDecoder` returns coordinates before the target
map Q.

## Outside the Lean project

### Cited from the literature
- The linear-recovery SDP of Foucart and Liao, Proposition 14, computes the optimal linear decoder; with the minimax value above it has the explicit optimum T* and value 1 + η²/2 in this instance (paragraph after Proposition 2).
- The Euclidean-noise result of Foucart and Liao, Theorem 8, gives the optimal decoder and squared error for the Euclidean noise ball from its weight program (last paragraph of Section 1).

### Reading of the source
- The zero-report programs in directions j = 1, 2 are the lower-bound programs of Foucart and Liao, Theorem 10 and Section 4.1; the directional programs are their M₁₁ and M₂₁ at the fixed decoder QD₁, and M₁₁ < M₂₁ is the failure of their condition (36) in the journal version, numbered (38) in the preprint (Proposition 1).

### Scope
- All estimates are direct quadratic certificates over real coordinates (Section 1.1, first paragraph).
