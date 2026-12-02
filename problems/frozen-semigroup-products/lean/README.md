# Nonconvergence of frozen semigroup products

This Lean project accompanies [the mathematical note](../frozen-semigroup-products.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `FrozenSemigroupProducts.lean`.

## Formal scope

FrozenSemigroupProducts constructs periodic bumps on the circle,
proves the almost-everywhere bound and uniform integral lower bound for
continuous minorants, and realizes the semigroups on real L².
The primary declarations are semigroup_zero, semigroup_add,
semigroup_norm_le_one, continuous_semigroup_compact_open_strong,
SelfSimilar.cofinal, family_diagonal, tendsto_family_off_diagonal,
and no_limit_for_selfSimilar.

## Correspondence with the note

The declarations below are in the `FrozenSemigroupProducts` namespace. The Boolean
argument `right` selects the right or the left endpoint rule.

| Note | Lean declarations |
| --- | --- |
| Proof of Theorem 1, periodic bumps, the support bound, Borel–Cantelli and the continuous minorants a_N ≤ a | `frequency_measurePreserving`, `measure_supportBound`, `ae_eventually_bump_zero`, `ae_summable_bumps`, `continuous_minorant`, `ae_minorant_le_rate` |
| Proof of Theorem 1, commuting contraction semigroups, translation conjugacy and compact-open strong continuity | `semigroup_zero`, `semigroup_add`, `semigroup_commute`, `semigroup_norm_le_one`, `continuous_semigroup_time`, `semigroup_conjugacy`, `continuous_semigroup_pair`, `continuous_semigroup_compact_open_strong` |
| Proof of Theorem 1, a full plateau in [s, t] and the uniform integral lower bound | `plateau`, `integral_bump_ge_one`, `exists_uniform_integral_minorant` |
| Proof of Theorem 1, tagged sums, the mesh bound and the norm bound e^{-M} | `Partition.taggedSum_error`, `Partition.ae_minorant_taggedSum_le`, `Partition.norm_frozen_le_of_rate_bound`, `Partition.exists_mesh_for_rate_bound` |
| Theorem 1, the norm limit along every cofinal system, the diagonal and no compact-open strong limit, for both endpoint rules on real L² | `tendsto_family_off_diagonal`, `family_diagonal`, `continuous_family_orbit`, `no_compact_open_strong_limit` |
| Paragraph after Theorem 1, self-similar systems are cofinal, and the negative answer for them | `SelfSimilar.exists_refinement`, `SelfSimilar.cofinal`, `SelfSimilar.directed`, `no_limit_for_selfSimilar` |

## Outside the Lean project

### Cited from the literature
- The second-derivative estimate of van der Corput (paragraph on Kato's imaginary multiplier).

### Reading of the source
- Dahya's Problem 7.3 asks whether the frozen products converge in the compact-open strong topology along a self-similar system ordered by refinement; for a fixed vector this means uniform convergence on every compact subset of the time triangle (Dahya, Section 7.3; Section 1, first paragraph).
- Self-similar partition systems are those of Dahya, Definition 7.1 (paragraph after Theorem 1).
- Kato's imaginary multiplier is his Equation (5.1); his positive multiplier, Equation (5.3), gives a continuous evolution that vanishes after crossing the spatial interval; Neidhardt, Stephan and Zagrebnov use related Riemann sums for autonomous Trotter splitting, Section 3 (last paragraph before the Lean paragraph).

### Scope
- The periodic plateaus give the uniform integral bound directly (last paragraph before the Lean paragraph).

### Argued in the note
- Theorem 1 for complex L² (Theorem 1, last sentence; proof, last sentence).
- Kato's imaginary multiplier on L²(a, b; ℂ): compact-open strong continuity, weak convergence of the frozen product to zero at (t, s) = (1, 0) through the van der Corput bound O(√mesh(Ξ)), and no strong limit at this pair (paragraph on Kato's imaginary multiplier).
- The positive multiplier of Arenz, Burgarth, Facchi and Hillier, Example 4.3: translation conjugates with the required continuity in τ, continuous minorants increasing to f, and operator-norm convergence to zero for each s < t (same paragraph).
