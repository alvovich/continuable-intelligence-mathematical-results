# Exact token-sliding distances on half-graphs

This Lean project accompanies [the mathematical note](../token-sliding-distances.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `TokenSlidingDistances.lean`.

## Formal scope

Import `TokenSlidingDistances`. The declarations below are in the
`TokenSlidingDistances` namespace.

| Declaration | Statement |
| --- | --- |
| `frozen_component`, `frozen_distance` | With a neighborhood cover of the omitted frozen tokens, the component of every legal initial position and all its local distances agree. |
| `reduced_weighted_distance_iff` | The weighted fixed-token distances and elementary slide distances agree on full configurations. |
| `halfGraph_signed_threshold`, `signedLabel_bound`, `halfGraph_twin_free` | The half-graphs have a signed-threshold realization and distinct open neighborhoods. |
| `configuration_card`, `configuration_independent`, `configuration_distance` | The explicitly indexed configurations have the stated size, independence and distance from the initial state. |
| `target_distance`, `exponential_closer_states` | On the 4k-vertex half-graph the target is exactly k slides away, and a family of exactly 2^k - 1 full configurations lies strictly closer. |
| `bottom_change_distance`, `bottom_change_agrees_above_first_two` | Two all-left configurations differing only at their first token are 2k slides apart and agree above the first two left positions. |
| `halfGraph_diameter` | Every pair of independent k-sets on a half-graph is joined by at most 5k legal slides. |
| `halfGraph_exact_shortest_interval_word` | For any equal-size independent endpoints in the complete half-graph, the interval-demand construction gives a split word that lifts to an elementary shortest walk between those exact endpoints. |
| `interval_service_shortest` | The local interval crossing bounds and gluing attain the minimum cost on the split line. |
| `omitted_isolated`, `edge_iff_of_covers` | Every added vertex of the reduced legal graph is isolated, so the local edges agree (Theorem 1). |
| `required_down_count`, `edge_crossings_lower`, `upBlock_all_demands`, `upBlock_cost_optimal`, `singleton_word_optimal`, `splice_closed_walk` | The forced down crossings on covered edges, the canonical block walk serving every demand at minimum cost, the uncovered-edge optimum, and the cost-preserving splicing of closed excursions (proof of Theorem 4). |
| `InclusionChain`, `GreatestIn`, `exists_greatestIn`, `covers_of_greatest_members`, `chain_representatives_cover` | In a neighborhood-inclusion chain every nonempty set of frozen tokens has a greatest member; keeping one greatest frozen token of each nonempty chain gives a retained set R as in Theorem 1 (paragraph after Theorem 1). |
| `SettlesInDistanceOrder`, `ExactDistance.unique`, `card_closer_le_idxOf`, `elementary_search_settles`, `weighted_search_settles` | A search that settles states in nondecreasing order of exact distance, and settles every state closer than a settled one, settles at least 2^k − 1 states before T on the pairs of Theorem 2, both in the weighted fixed-token graph (Dijkstra's algorithm) and in the elementary slide graph (breadth-first search) (paragraph after Theorem 2). |
| `requiredDowns`, `descend_length_sum`, `upBlock_length_formula`, `upBlock_exact_local_optimum` | The exact local optimum of a covered increasing block [a, b] is the sum over its edges i of 2d_i + 1{τ ≥ i} − 1{σ ≥ i} (proof of Theorem 4, "Optimizing one block"). |
| `serving_word_lifts`, `exampleStart`, `exampleTarget`, `example_coordinates`, `exampleDemands`, `example_upDemands`, `example_downDemands`, `example_split_walk`, `example_line_optimum`, `example_union_optimum`, `example_distance` | In H₅, from coordinates (1, 2, 4) all on the right to (2, 4, 5) all on the left, the demands are [1, 2] and [2, 3], the exact distance is nine, attained by the split walk 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, and the union demand [1, 3] gives eleven (example after Theorem 4). |

In the Lean model both sides have zero-based indices. The right side is
indexed in reverse. Thus the edge condition is `right ≤ left`.

In `ExampleH5` the configurations are given by their split and shifted values,
the note's coordinates minus the one-based label index. A search is modelled by
the order in which it settles states (`SettlesInDistanceOrder`).

The exact theorem is in `TokenSlidingDistances/Shortest/CompleteHalfGraphShortest.lean`.
Its conclusion concerns the original independent sets and the literal number
of elementary slides. The next question is the shortest-route question for the
full threshold-signed class.

## Outside the Lean project

### Cited from the literature
- A slide on a half-graph can move only the greatest occupied index on its original side, and arrives at the greatest occupied index on the other side: Ismaili Alaoui, Section 4, Lemma 4 and Corollary 2 (proof of Theorem 3).

### Reading of the source
- Question 2 of Ismaili Alaoui, Section 5, asks whether shortest token-sliding sequences on threshold signed graphs can be computed in polynomial time (Section 1, first paragraph).
- The two chains of Ismaili Alaoui, Section 4, Lemma 8, are neighborhood-inclusion chains, and the invariance of the token order is the one used in his Lemma 9 (paragraph after Theorem 1; proof of Theorem 3).
- Fox-Epstein et al., Theorem 1, give a quadratic-in-k route bound for reachable pairs on bipartite permutation graphs; the shortest-route theorem of Aoike et al., Theorem 2, applies to maximum independent sets of bipartite permutation graphs (paragraph after Theorem 3).

### Scope
- The linear-length construction is specific to half-graphs, and the witnesses of Theorem 2 use k tokens where a side has 2k vertices (paragraph after Theorem 3).

### Argued in the note
- After sorting the endpoint coordinates, the explicit procedure computes the distance and a shortest route with O(nk² + k² + 1) elementary arithmetic and list operations (Theorem 4 and the last paragraph of its proof).
