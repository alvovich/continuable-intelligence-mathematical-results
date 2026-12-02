# Exchange distances for unions of arborescences

SOTA PROJECT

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
precompiled Mathlib files. The entry point is `ArborescenceDistances.lean`.

## Main statements

The graph model stores each arc identifier with its tail and head, and
uses a surjective block label in a topological order. The mathematical
note obtains these labels from the SCCs. The proofs apply to any ordered
block decomposition satisfying this interface. The ordinary factor
vertices are represented by their original labels and a dummy root by
`none`. Paths reach exactly the required ordinary vertices. `none` in
the separate root-constraint parameter allows unrestricted source roots.

| Declaration | Statement |
| --- | --- |
| `Digraph.root_in_zero`, `Digraph.source_iff_zero` | Each spanning root is in the first block, which is the unique source when a spanning tree exists. |
| `Digraph.tree_restrict`, `Digraph.tree_glue` | Spanning trees restrict to local trees and can be glued with all original arc tails restored. |
| `Digraph.feasibleEquiv`, `Digraph.exchange_iff_product` | Arc-union feasibility and one-arc exchange adjacency give the Cartesian product. |
| `Digraph.walk_iff_local`, `Digraph.shortest_eq_sum` | Exact global walk lengths split into sums, and factor shortest walks yield a global shortest walk of their total length. |
| `counts_eq_iff_perm`, `refined_counts_pin` | Class counts characterize permutation orbits, and endpoint membership bits pin the endpoint sets. |
| `Digraph.local_quotient_within_iff` | Every path-length bound is equivalent in the local graph and its endpoint-refined quotient. |
| `encoded_card_le`, `cut_at_least_k`, `source_saturation` | Vector capacity and arithmetic ingredients for the bounded-component and simple-digraph results. |
| `exists_ordered_scc_digraph`, `sccIndex_correct`, `sccIndex_ordered` | The strongly connected components of the input digraph give an ordered block decomposition. |
| `Digraph.local_feasible_card` | Every factor state has k\|C\| arcs, and k(\|C_0\| − 1) at the source factor. |
| `Digraph.local_count_vectors_bound`, `Digraph.local_simple_count_vectors_bound` | Quotient state bounds; for a loopless simple input a factor with t original vertices has at most 2^{t(t−1)}(k+1)^{4t} quotient states. |
| `Digraph.local_quotientEdge_iff_transfer`, `Digraph.local_realize_transfer` | Quotient edges are the feasible one-unit transfers between classes, and each is realized by an actual arc exchange from any representative. |
| `inputFeasible_fixed_iff_constraints` | Edmonds's rooted cut criterion: exact indegrees and every rooted cut at least k characterize a prescribed-root packing. |
| `augmented_of_free`, `free_of_deficit_augmentation` | The deficit super-root construction for unrestricted roots, in both directions. |
| `minimumCutAtLeast_correct`, `rootedAcceptPoly_correct`, `freeAcceptPoly_correct`, `Digraph.localAcceptPoly_correct` | The minimum-cut feasibility test for both root conventions. |
| `input_shortest_trace_fpt` | The search on compressed states uses at most 8(k+1)^{40s²}(\|V\|+\|A\|+1)^4 charged probes, where s is the maximum SCC size. |
| `Digraph.small_nonsource_monotone`, `Digraph.small_source_monotone`, `small_simple_free_of_size`, `small_fixed_unique`, `small_free_unique`, `cut_at_least_k`, `source_saturation` | The monotone route in dummy-root and source factors when every SCC has at most k + 1 vertices. |

## Main verification

`input_shortest_trace_spec` verifies shortest original exchange recovery
or failure, from the actual listed input graph. The graph decomposition,
packing test, residual directed minimum cuts and quantified search probe
bounds are all derived. `input_small_simple_monotone` and
`input_dag_monotone` verify the distance and monotone sequence formulas.

## Outside the Lean project

### Reading of the source

- Kobayashi, Mahara and Schwarcz ask whether a shortest exchange sequence between two unions of k arc-disjoint spanning out-arborescences can be found in polynomial time, Section 9 of their paper (first paragraph).
- The out-arborescence definition used here agrees with the acyclic indegree definition in Section 2 of Kobayashi, Mahara and Schwarcz (Section 1, first paragraph).
- Fujishige's proof of a packing existence theorem also uses restriction and gluing by SCCs, proof of Theorem 2.1 (proof of Theorem 1).
- The rooted cut criterion is Edmonds's theorem as stated in Kobayashi, Mahara and Schwarcz, Theorem 2.1, and the deficit-root step is their super-root construction, Section 5 (proof of Theorem 2).
- For k = 1, Ito et al. prove a monotone shortest sequence for arbitrary digraphs, Theorem 2 of their paper (paragraph after Proposition 3).

### Scope

- The next question is the general shortest-sequence problem with unbounded SCC size and k > 1 (paragraph after Proposition 3).
