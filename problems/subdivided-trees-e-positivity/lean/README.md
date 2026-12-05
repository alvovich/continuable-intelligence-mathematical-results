# Subdivided trees that are not e-positive

This Lean project accompanies the note of the same title by SOTA PROJECT. The conjecture is from
S. Dahlberg, A. She and S. van Willigenburg, arXiv:1901.02468.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `SubdividedTrees.lean`.

| Module | Content |
| --- | --- |
| `SubdividedTrees.Statement` | the chromatic symmetric polynomial, e-positivity, the subdivided tree, the statement |
| `SubdividedTrees.Weights` | colour weights in the dual numbers, the transfer through a subdivided edge, the weighted sum |
| `SubdividedTrees.Coded` | trees given by parents, the value of the chromatic polynomial, the theorem in coded form |
| `SubdividedTrees.Main` | coded form of a rooted tree, invariance under isomorphism, the theorem |
| `SubdividedTrees.Sanity` | the subdivided graph is a tree with `2 |V| + 1` vertices; degree of `r` |
| `SubdividedTrees.Coefficient` | the coefficient of `e_(3, 2^t)` in every expansion; its sign |
| `SubdividedTrees.Expansion` | existence of the expansion (fundamental theorem); the coefficient without hypothesis |

## Formal scope

`SubdividedTrees.main` proves `Statement`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SubdividedTrees.main`, `SubdividedTrees.not_isEPositive_coded` |
| `thm:coeff` | `SubdividedTrees.coeff_exists`, `SubdividedTrees.exists_expansion`, `SubdividedTrees.exists_expansion_of_symmetric`, `SubdividedTrees.chromatic_isSymmetric`, `SubdividedTrees.chromatic_isHomogeneous`, `SubdividedTrees.coeff`, `SubdividedTrees.coeff_neg`, `SubdividedTrees.exists_top`, `SubdividedTrees.coeff_coded`, `SubdividedTrees.prod_eval_exact`, `SubdividedTrees.degree_code`, `SubdividedTrees.card_parent_children` |
| `prop:tree` | `SubdividedTrees.isTree_subdivided`, `SubdividedTrees.four_neighbours`, `SubdividedTrees.adj_root` |
| `lem:code` | `SubdividedTrees.exists_code`, `SubdividedTrees.rename_adj`, `SubdividedTrees.isEPositive_congr`, `SubdividedTrees.chromatic_congr` |
| `lem:esymm` | `SubdividedTrees.aeval_esymm` |
| `lem:delta` | `SubdividedTrees.exists_delta`, `SubdividedTrees.prod_eval` |
| `lem:transfer` | `SubdividedTrees.transfer_weight`, `SubdividedTrees.both_eq`, `SubdividedTrees.transfer_eq` |
| `prop:total` | `SubdividedTrees.total_eq`, `SubdividedTrees.total_succ`, `SubdividedTrees.merge_weight`, `SubdividedTrees.accum_succ` |
| `prop:chromatic` | `SubdividedTrees.aeval_chromatic`, `SubdividedTrees.proper_iff` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1 | `SubdividedTrees.chromatic`, `SubdividedTrees.IsEPositive`, `SubdividedTrees.Vertex`, `SubdividedTrees.link`, `SubdividedTrees.subdivided` |
| Section 2 | `SubdividedTrees.Code`, `SubdividedTrees.codeLink`, `SubdividedTrees.coded`, `SubdividedTrees.rename`, `SubdividedTrees.isTree_coded`, `SubdividedTrees.card_code` |
| Section 3 | `SubdividedTrees.topParts`, `SubdividedTrees.val`, `SubdividedTrees.eval`, `SubdividedTrees.both`, `SubdividedTrees.factor`, `SubdividedTrees.weight`, `SubdividedTrees.total`, `SubdividedTrees.children`, `SubdividedTrees.accum`, `SubdividedTrees.sum_val` |

Not claimed in Lean:

* the remarks on the literature;
* which of the trees have a partition into connected parts of every type.
