# Maximal vicinal prefixes for token jumping

This Lean project accompanies [the mathematical note](../vicinal-prefix-counting.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `VicinalCapacity.lean`.

## Formal scope

The entry point is VicinalCapacity.lean. The declarations below are in
the VicinalCapacity namespace.

| Note | Lean declarations |
| --- | --- |
| Feasibility and tight witnesses | valid_iff, maximal_has_tight_witness |
| Cycle seeds and general upper bound | representative_count, witness_code_bound, capacity_count_upper |
| Half-graphs and exact chain width | halfGraph, halfGraph_order, halfGraph_ordered, halfGraph_exact_width |
| Family of maximal vectors, count and total | half_valid_iff, half_maximal_iff, halfCapEquiv, half_cap_count, half_cap_total |
| Common length and connectivity | half_cap_common, half_cap_graph_connected, half_full_caps_jump_connected |
| Normalization and box lifting | normalize_to_prefix, box_connected, cap_boxes_near_iff |
| Sliding obstruction | jump_not_slide_same_prefix |
| Exponent ⌊d/2⌋ and no uniform bound f(d)n^c for the reachable component (paragraph after Theorem 1) | half_component_card, half_exponent_attained, no_uniform_polynomial_bound |

Positions in Lean are zero-based. The general count uses a bound n on
prefix lengths, which can be the total vertex count. In the example the
only required bound is L ≤ n. The reflexive adjacency test Near k is
k ≤ common a b + 1 and induces the same reachability as the
distinct-vertex graph in the note. The next questions are the
fixed-parameter questions in Ismaili Alaoui, Question 1.

## Outside the Lean project

### Reading of the source
- Vicinal chains are those of Ismaili Alaoui, Definition 2 (Section 1, first paragraph).
- The maximal choices in one half-graph component are the classical single-component count of Couturier et al., Lemma 1 (proof of Theorem 1).
- The normalization step is that of Ismaili Alaoui, Section 3, and the box crossing is the independence-cover criterion of Agrawal, Hait and Mouawad, Section 7, applied to the normalized states (proof of Proposition 1).

### Scope
- The bound of Theorem 1 is a size bound for the representation by maximal prefix vectors (paragraph after Theorem 1).

### Argued in the note
- Proposition 1: for k ≥ 1, two endpoints normalized to prefixes with the same chain occupancies are reachable by token jumping exactly when their containing maximal prefix vectors lie in the same component of the graph of Theorem 1, and the containing vectors may be chosen independently; this composes the formal normalization and box results (Proposition 1 and its proof).
