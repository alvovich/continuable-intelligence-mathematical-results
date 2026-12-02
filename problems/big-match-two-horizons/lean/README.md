# A common clock policy for two horizons in the Big Match

This standalone Lean project accompanies the note by SOTA PROJECT. It uses the signed Big Match of Hansen, Ibsen-Jensen and
Neyman, with rounds indexed from zero.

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
precompiled Mathlib files. The entry point is `BigMatchHorizons.lean`.

## Statements

The entry point is BigMatchHorizons.lean; it imports the modules Profile,
History, TwoHorizons, Opponents and Attainment in the directory
BigMatchHorizons, and Model through them. The declarations below are in the namespace
BigMatchHorizons.

| Note | Lean declarations |
| --- | --- |
| Feasible masses, hazard realization, expected total payoff and adverse word | hazard_realizes, expectedTotal_eq, minimum_expectedTotal |
| Profile up to the countdown mass, exact attainment and joining adjacent pieces | exact_profile_piece, profile_cover, profile_join |
| Profile from the countdown mass through total mass one, including the joining endpoint | exact_profile_above |
| Exact extension after a fixed prefix and finite cutoff obstruction | extendMass_feasible, extendMass_long_loss, triangle_cutoff |
| Infimum over a common clock policy, finite error bounds and both limits | sharedLoss_limit_bound, sharedLoss_tendsto_prefix, prefixLimit_golden_bound, prefixLimit_tendsto_golden |
| Greatest common guarantee for horizons one and M with full-history behavior | exact_two_horizon_history |
| Against a fixed policy a pure opponent determines one sign word, every word is admissible, and a randomized opponent (a finite mixture of pure plans) keeps every guarantee valid for every word | PurePlan, planHistory, planWord, planTotal, planTotal_eq_historyTotal, wordPlan, planWord_wordPlan, mixture_guarantee |
| The infimum V_{n,m} over one clock-only policy feasible at m is attained, by continuity on the compact simplex of stopping masses | extendVec, massSimplex, isCompact_massSimplex, exists_feasible_minimizer, sharedLoss_attained |
| The infimum over feasible prefixes of max{L_n(p), q} equals B_n = min over 0 ≤ q ≤ 1 of max{F_n(q), q}, attained | profile, profile_isLeast, prefixLimit_isLeast |

The inner limit in Lean uses the infimum of the maximum of the short
loss and the stopping mass over feasible prefixes. The long-horizon
value in Lean takes its infimum over the same mass policy at both
horizons. The full-history theorem in Lean represents the unabsorbed
history by the list of previous opponent moves, since all preceding
Player 1 moves on that history continued. A pure opponent plan is a map
from these histories to signs; a randomized opponent is a finite mixture
of pure plans. `profile n q` is the minimum of the short loss at stopping
mass q, the function F_n of Theorem 1.

## Outside the Lean project

### Reading of the source

- The payoffs and simultaneous moves are those of Hansen, Ibsen-Jensen and Neyman, Sections 2.3 and 4 (Section 1, first paragraph).
- The fixed-horizon countdown p_i = 1/(n+1) is the known policy of Hansen, Ibsen-Jensen and Neyman, Section 1 (end of Section 1).
- Hansen, Ibsen-Jensen and Neyman's asymptotic result concerns one fixed policy on an unbounded range of horizons; their public-memory theorem (arXiv:2505.02623, Theorem 2) concerns fixed policies with a bounded public memory alphabet; their recall question (Section 5.2) concerns growing suffixes (paragraph after Theorem 3).

### Scope

- The two-horizon result fixes a shared policy and lets the opponent best-respond separately to the two horizons; Theorem 2 gives a finite quantitative benchmark for zero recall, and Theorem 3 has full-history scope for the pair 1, M (paragraph after Theorem 3).
