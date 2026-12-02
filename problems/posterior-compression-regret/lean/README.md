# The regret cost of Lipschitz posterior responses in a signaling game

This standalone Lean project accompanies the note by SOTA PROJECT.
It uses the signaling game of Tang, Subramanian and Teneketzis, *Information
Compression in Dynamic Games*, §6, Example 8.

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
precompiled Mathlib files. The entry point is `PosteriorRegret.lean`.

## Proofs

The entry point is PosteriorRegret.lean. The note's formulas use the same
behavioral probabilities a, b, r, s and signaling reward c.

| Result | Lean declarations in PosteriorRegret |
| --- | --- |
| The expected reward and Bayes formulas from the four type-signal masses | payoff_is_expected_reward, signal_marginals, bayes_posteriors, plusPosterior_is_prob, minusPosterior_is_prob |
| Exact extrema over both full-history deviation spaces | bestAlice_exact, bestBob_exact, regretBound_iff |
| The source's unique saddle and the posterior obstruction | equilibrium_attains, equilibrium_unique, no_posterior_equilibrium |
| Perturbation with exact regrets and an optimal-slope decoder for that family | perturbed_posteriors, exact_perturbed_regrets, decoder_values, decoder_lipschitz, decoder_lipschitz_necessary |
| Arbitrarily small regret and a limit outside the profile class | approximate_regret_arbitrarily_small, equilibrium_in_closure, equilibrium_outside, posteriorProfiles_not_closed |
| Positive regret with a fixed Lipschitz bound and the constructive upper bound | optimal_regret_lower, local_lipschitz_regret_bound, bounded_decoder_upper |
| Exact regret of the bounded decoder, the interval decoder domain, and identification of the actual infimum | bounded_decoder_upper_exact, lipschitzProfile_iff_interval, optimalRegret_eq_sInf_max, optimal_regret_pos |
| Sharp asymptotic for the actual infimum | optimal_regret_sandwich, optimal_regret_sharp_limit |
| Section 1, posterior responses on [0,1] or on the real line, and admissibility of a constant response | lipschitzProfile_iff_interval, admissibleRegrets_nonempty |
| Proof of Theorem 1, the saddle identities, the margin estimates (2) and (3), the inverse linear maps and the coefficient bounds (4) | payoff_eq_of_alice_equilibrium, payoff_eq_of_bob_equilibrium, bestAlice_margin, bestBob_margin, alice_displacement_le_coefficients, bob_displacement_le_coefficients, regret_controls_coefficients, regret_controls_displacement |
| Proof of Theorem 1, the lower estimates: signal weights, centered posterior identities, response separation and the bound (7) | small_regret_signal_weights, plusPosterior_center, minusPosterior_center, posterior_gap, response_separation, lipschitz_regret_lower, local_lipschitz_regret_bound |

The decoder conditions use Bayes posteriors on signals of positive probability.
The global lower bound applies to all valid profiles, and the small-regret case
proves that both signals occur. The result is an ex ante unilateral-regret
statement in this game. The next question is the general existence question
for strategy-dependent compression.

## Outside the Lean project

### Reading of the source
- The game is Example 8 of Tang, Subramanian and Teneketzis (Example 6.1 in the preprint), written with the behavioral probabilities a, b, r, s (Section 1, first paragraph).
- The identities at (a\*, b\*, r\*, s\*) exhibit the saddle of Proposition 3 of Tang, Subramanian and Teneketzis (proof of Theorem 1, first paragraph).

### Scope
- The result concerns this signaling game and ex ante unilateral regret (paragraph "Verification").
