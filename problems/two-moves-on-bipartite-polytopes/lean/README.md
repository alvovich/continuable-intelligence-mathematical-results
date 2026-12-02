# Two moves on bipartite independent-set polytopes

This Lean project accompanies the note by SOTA PROJECT.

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
precompiled Mathlib files. The entry point is `TwoMoveBipartite.lean`.

## Statements

The declarations below are in the `TwoMoveBipartite` namespace.

| Note | Lean declarations |
| --- | --- |
| Induced connected differences and upper coordinates | `connected_iff_induced`, `upper_flip_iff_independent`, `flip_move_iff`, `move_comparable` |
| At most two moves | `independent_two_test` |
| Intermediate state between comparable endpoints | `interval_two` |
| Common upper neighbor for incomparable endpoints | `common_upper_pruning`, `surviving_exact`, `feasible_subset_surviving` |
| Bounded stabilization | `iterate_fixed` |
| Whole-component criterion and incidence test | `common_upper_comparable`, `connected_union_iff_touches` |
| Common lower neighbor by duality | `common_lower_as_upper` |
| Star separation at threshold two | `star_separation` |
| Star with the center held absent: every move changes one leaf, and the restricted distance from all leaves to the empty set is the number t of leaves | `Route`, `restricted_move_card`, `restricted_route_card`, `restricted_route_to_empty`, `restricted_distance`, `star_temporary_vertex` |
| Chvátal's adjacency criterion on the real independent-set polytope | `independentPolytope_vertices`, `polytopeEdge_iff_connected_difference`, `polytope_walk_two_iff` |
| Shortest route of length at most two from adjacency lists | `listedShortestAtMostTwo_sound`, `listedShortestAtMostTwo_none_iff` |

The project identifies actual polytope edges. The executable
`listedShortestAtMostTwo` returns a shortest route of length at most two
or certifies that none exists. It takes adjacency lists and returns the
middle independent set in the original coordinates when needed.

The declarations `measuredRoute_comparable`, `measuredRoute_general` and
`route_storage_bound` verify the adjacency-list resource bounds.

A restricted route is a sequence of moves whose intermediate and final states
are leaf sets; `restricted_distance` holds for every number of leaves, and
`star_temporary_vertex` combines it with `star_separation` for t ≥ 3.

## Outside the Lean project

### Cited from the literature
- Chvátal's adjacency criterion: distinct independent sets are adjacent on the polytope exactly when G[I △ J] is connected (Chvátal; Cardinal et al.) (paragraph after Theorem 1).

### Reading of the source
- Cardinal et al. give an exact algorithm on bipartite chain graphs, prove hardness at distance two on bounded-degree planar graphs, and ask about the complexity on general bipartite and distance-hereditary graphs (Fig. 1 and Section 6) (paragraph after Theorem 1).
- The coordinate change I ↦ I △ R is Stanley's height-two case of order and chain polytope equivalence, Theorem 2.3 (Section 1, first paragraph).
- In flipped coordinates, comparability of adjacent upper sets is Observation 26 in the proceedings version and Observation 27 in the expanded version of Cardinal et al.; the component-flipping upper bound is their Observation 5 (Section 1).
- Cardinal et al. give the same distance separation on degree-three caterpillars and unicyclic graphs (Section 5, Remark) (paragraph "A role for temporary vertices").

### Scope
- Connected induced subgraphs are nonempty; Theorem 1 treats the threshold two on general bipartite graphs (paragraph after Theorem 1).
