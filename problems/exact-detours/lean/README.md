# Exact detours in token sliding on subdivided stars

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
precompiled Mathlib files. The entry point is `PathCoverDetours.lean`.

## Main statements

The declarations are in the `PathCoverDetours` namespace.

| Declaration | Statement |
| --- | --- |
| `cover_iff_exact`, `cover_iff_intervals_prefixes` | Coverage of simple paths on exactly k vertices agrees with coverage of longer paths and with the arm interval and center prefix conditions. |
| `preparation_forced`, `ordered_upper`, `preparation_length` | Before the first center move, the first long-arm position and subsequent gaps force an inward displacement of at least r times the shift. |
| `attaining_route`, `distance_lower`, `exact_distance` | The specified route attains the exact shortest length for every k ≥ 3 and r ≥ 1. Every elementary slide uses the actual finite graph and preserves the cover property. |
| `Route.transport_identity`, `endpoint_transport` | In a four-arm subdivided star, length equals net cut transport plus twice the paired crossings. The two distinguished endpoints have net transport two. |
| `minimum_cancellation` | Every route has at least r times the shift in paired crossings, and the attaining route has exactly that many. |
| `configuration_cover`, `source`, `target` | The two endpoint configurations are k-path vertex covers. |
| `transport_does_not_bound_distance` | For each fixed k ≥ 3, no function of the net transport alone bounds the distance: for every f some member of the family has every route longer than f of its transport. |
| `card_vertex`, `route_length_linear_lower`, `exact_distance_le_two_card` | The order of the subdivided star is 1 + 3⌊k/2⌋ + kr; every route has 2 · order ≤ k · length + 2(1 + 3⌊k/2⌋), and the exact distance is at most twice the order, so the family requires a linear number of slides in its order. |

The note numbers each arm from one. The Lean depths start at zero.
The formal identity is for subdivided stars with four arms.

## Outside the Lean project

### Reading of the source
- Hoang asks whether all reachable pairs on trees admit routes of polynomial length for fixed k ≥ 3, and in particular whether a quadratic bound holds (Hoang, Section 6; first paragraph).
- The test through the center is the spider case of Hoang's slide criterion, Lemma 2.1 (Cover criterion).
- Hoang, Khorramian and Uehara use the same crossing decomposition for independent sets on spiders, Section 2 and Lemma 2 (Crossing accounting).
- Hoang, Suzuki and Yagita prove exact shortest lengths on paths using the sum of sorted token displacements, Section 4.2.1 and Theorem 13; Hoang gives a quadratic local normalization on a properly rooted side, Lemma 5.2; the example quantifies a different cost, the minimum displacement that must be reversed in an arm whose endpoint configurations agree (Relation to previous work).

### Scope
- The next question is whether the general quadratic upper bound holds (Crossing accounting, last sentence).

### Argued in the note
- For every tree, every edge cut and every route, P_e − Q_e = |T ∩ C_e| − |S ∩ C_e| and the length equals D + 2 Σ_e min(P_e, Q_e) (Crossing accounting).
