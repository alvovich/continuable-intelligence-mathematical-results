# Positive realization order at quarter-turn poles

This project accompanies the note by SOTA PROJECT.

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
precompiled Mathlib files. The entry point is `PositiveRealizationOrder.lean`.

## Statement correspondence

| Note | Lean declaration |
| --- | --- |
| Realization Hankel factorization and ordinary dimension lower bound | hankel_factor, hankel_nonneg_factor, order_at_least_three |
| Hankel determinant and forced three-state recurrence data | hankel_signal_det, rec3_coefficients, forced_spectral_data |
| Spectral obstruction and diagonal equality | radius_sq_le_third, boundary_diagonal |
| Theorem 1 from the reduced transfer denominator and its explicit witness | boundary_order_three_iff_of_laurent_denominator, boundary_realizes |
| Four-state companion and its all-index moment identity | positive_order_four, companion4_realizes |
| Theorem 2 | cosine_minimal_order, sine_boundary_minimal_order |
| Literal controllable Markov companion matrices and their exact minimum orders | positiveCompanion_iff_recurrence, cosine_companion_order_four, sine_companion_order_four |
| Finite Hankel nonnegative rank is bounded by positive realization order | hankel_nonnegative_rank_le_order |
| Every finite rectangular cosine Hankel block has nonnegative rank at most three, with equality for the leading three-by-three block | cosine_nonnegative_rank_le_three, cosine_leading_nonnegative_rank |
| Theorem 3, exact nonnegative rank and exact positive order | sine_robust_nonnegative_rank_four, sine_robust_minimal_order_four |
| The displayed strict witness amplitude, positivity of every impulse coefficient, exact positive order and leading Hankel nonnegative rank four | sine_exact_amplitude |
| The three main results together, including the witness at its stated amplitude | quarter_turn_positive_realization |
| Actual Laurent series, three simple poles and the exact denominator | quarterTurn_hasSum_transfer, quarterTurn_exact_rescaled_poles, quarterTurn_exact_rescaled_denominator |
| Positive rescaling preserves positive and companion orders and all finite nonnegative Hankel ranks | hasPositiveOrder_rescale_iff, positiveCompanion_rescale_iff, hankel_nonnegFactor_rescale_iff |

Every declaration is in the PositiveRealizationOrder namespace.
Realizes uses actual matrix powers and requires equality at every natural
index. NonnegativeRank.rank is the attained minimum number of nonnegative
rank-one factors of a finite matrix. PositiveRecurrence encodes a monic
companion recurrence with nonnegative coefficients on its right-hand side
and nonnegative initial moments. HasReducedQuarterTurnLaurentDenominator
expresses the reduced transfer denominator using a coprime numerator and
formal power series.

## Outside the Lean project

### Reading of the source
- Positive realizations, the least state dimension d_+ and the Markov companion dimension N_M follow Taghavian–Sjölund, Sections II–III; their pole criterion, Section V, (24), certifies exactness of a companion upper bound when a pole lies outside the preceding Karpelevič region (first paragraph).
- The spectral triangle and the circulant construction are classical, Ran–Teng, Sections 1–2, Propositions 2, 3 and 7; the coefficient criterion uses the corresponding input–output moments (paragraph after Theorem 1).
- The F_r order transition coincides with the classical pole boundary; for r > 1/√3, order four for these poles already follows from the companion upper bound and the pole test of Taghavian–Sjölund, Theorem 1 and Section V, (24) (paragraph after Theorem 2).
- At r = 1 the factorization of Section 3 is Example 4 of Benvenuti–Farina up to a factor of eight (Section 3, first paragraph).
- The zero-diagonal certificate at a = 1, together with Bocci–Carlini–Rapallo, Theorem 3.1, already gives persistence for a sufficiently close to one (paragraph after Theorem 3).

### Scope
- At the boundary r^2 = 1/3, Theorem 1 gives the sharp coefficient test (paragraph after Theorem 3, last sentence).
