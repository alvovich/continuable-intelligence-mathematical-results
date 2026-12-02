# Binary tree minors and reconfiguration buffers in symmetric bipartite doubles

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
precompiled Mathlib files. The entry point is `DoubleTreeMinors.lean`.

## Checked graph results

The project constructs the doubled topological model from an ordinary
binary tree minor, proves the exact side buffer and the hereditary TAR
bound, and derives the complete binary-tree example on the original
graph. The bounded-treewidth refinement is proved by constructing a
path decomposition or the required complete binary subdivision.

The declarations below are in the namespace `DoubleTreeMinors`.

| Note | Lean declarations |
| --- | --- |
| Alternating lifts of a simple path: same length, disjoint, supports partition the two copies | `lift_length`, `lift_isPath`, `lift_disjoint`, `mem_lift_union` |
| Theorem 1: a topological model of an outdegree-two orientation lifts to a BTD model | `TopologicalModel.toDoubleModel`, `TopologicalModel.toDoubleExact` |
| Corollary 2: a binary tree minor gives a topological model and a BTD model | `OrdinaryMinorModel.exists_topological`, `OrdinaryMinorModel.exists_double` |
| Proposition 3: b(D(H)) = 1 + pw(H), with optimal monotonicity and vertex separation | `cover_route_crusade`, `Crusade.optimal_growing_after_first`, `width_iff_internal_boundary`, `width_iff_external_boundary`, `cover_route_iff_pathwidth`, `side_tar_iff_cover`, `side_tar_iff_pathwidth` |
| Theorem 4: excluding T gives b(D(H)) ≤ t − 1, with the forest-minor pathwidth bound; sharpness on K_{t−1} and the complete double | `Separation.tree_model_of_large_width`, `excluded_tree_width`, `excluded_tree_buffer`, `complete_double_cover_route_iff`, `complete_double_exact_tar`, `complete_sharp_excluded` |
| Corollary 5: TAR(G) ≤ 2t − 3 on the hereditary closure, via doubled bags and the TAR pathwidth bound | `induced_double_width_bound`, `excluded_tree_induced_width`, `tar_of_width`, `excluded_tree_induced_tar` |
| Corollary 6: bounded base treewidth and complete binary trees | `pathwidth_or_fork`, `excluded_binary_bounded_treewidth_width`, `excluded_binary_bounded_treewidth_buffer`, `excluded_binary_bounded_treewidth_induced_tar` |
| Example 7: the relabelled Marin family, its two maximum independent sets and buffer 1 + ⌈k/2⌉ | `Binary.marinIso`, `Binary.marin_maximum_iff`, `double_maximum_iff`, `Binary.exact_pathwidth`, `Binary.marin_exact_buffer` |

## Outside the Lean project

### Reading of the source

- De Berg, Jansen and Mukherjee asked whether hereditary classes with unbounded TAR buffers must contain arbitrarily deep complete binary trees as bipartite topological double minors, Section 6 of their paper (first paragraph).
- The BTD model is Definition 4 of the arXiv version of de Berg, Jansen and Mukherjee, and the construction's disjoint link interiors imply the disjointness required there (Section 1, second paragraph).
- Optimal monotonicity is Lokshtanov and Mouawad, Theorem 2; vertex separation equals pathwidth by Kinnersley's theorem as stated in Bodlaender, Theorem 51; the forest-minor pathwidth theorem is Seymour's Theorem 1.1; the TAR pathwidth upper bound is de Berg, Jansen and Mukherjee, Theorem 13; the treewidth-pathwidth bound is Groenland, Joret, Nadara and Walczak, Theorem 1.1; the tree pathwidth formula is Scheffler's, as stated in Bodlaender, Theorem 67 (proofs of Proposition 3, Theorem 4, Corollaries 5 and 6, Example 7).
- The side identity also follows from Bulteau, Marchand and Ponty's matching-contraction formula, Proposition 4, with their interval-overlap convention for directed pathwidth; the symmetric contraction leaves the vertex separation problem of H (paragraph after Proposition 3).
- The family G_k is the one used in Marin's hard-core mixing lower bound, Section 5.3, Lemma 12, with maximum independent sets as in Lemma 12(a) (Example 7).

### Scope

- The next question is the general conjecture of de Berg, Jansen and Mukherjee (first paragraph).
