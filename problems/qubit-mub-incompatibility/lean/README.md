# The least depolarising robustness of two orthonormal bases of C^3

This Lean project accompanies the note "The least depolarising robustness of two orthonormal bases of
C^3" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `QubitMub.lean`. The main theorems are `QubitMub.main`, of type
`QubitMub.Statement`, and `QubitMub.mainEvery`, of type `QubitMub.StatementEvery`; the definitions and
the statements are in `QubitMub/Statement.lean`.

## Formal scope

`robustness A B` is the incompatibility depolarising robustness of arXiv:1906.00448v5 (Definition 3,
Eq. (2), with the noise (22) of Section III.A): the supremum of the `η ∈ [0, 1]` for which the
families `η A_i + (1 - η) tr(A_i) 1 / d` and `η B_j + (1 - η) tr(B_j) 1 / d` are the marginals of a
family of positive semidefinite matrices. `qMUBValue d = (1/2) (1 + √2 / (d + √2))` is the number of
Eq. (80). A pair of rank-one projective measurements of `C^d` is `measurement a`, `measurement b` for
two orthonormal bases `a`, `b` (`QubitMub.exists_basis_of_projections`,
`QubitMub.measurement_projection`). `IsQMUB a b` says that the overlap matrix is the matrix `U` of
Eq. (78).

`Statement` (dimension three) says:

1. for all orthonormal bases `a`, `b` of `C^3` the pair depolarised with `η = qMUBValue 3` is jointly
   measurable;
2. for all `a`, `b` with `IsQMUB a b` the robustness is `qMUBValue 3`;
3. `qMUBValue 3` is the least element of the set of the robustnesses of all pairs of orthonormal bases
   of `C^3`.

`StatementEvery` (every dimension) says, for all `d` and all orthonormal bases `a`, `b` of `C^d`:

1. if all overlaps `|⟨a_i, b_j⟩|` but one arbitrary overlap are at most `697/1000`, then the pair
   depolarised with `η = qMUBValue d` is jointly measurable, and the robustness is at least
   `qMUBValue d`;
2. the same if two overlaps in different rows and columns are at least `1/√2` and all the others are
   at most `681/1000`.

| Note | Lean declarations |
| --- | --- |
| `thm:three` | `QubitMub.main`, `QubitMub.jointlyMeasurable_three`, `QubitMub.robustness_of_isQMUB`, `QubitMub.jointlyMeasurable_robustness`, `QubitMub.le_robustness_three`, `QubitMub.exists_isQMUB` |
| `thm:every` | `QubitMub.mainEvery`, `QubitMub.jointlyMeasurable_of_oneLarge`, `QubitMub.jointlyMeasurable_of_twoLarge` |
| `prop:source` | `QubitMub.sourceBound`, `QubitMub.criticalOverlap`, `QubitMub.le_sourceBound_iff`, `QubitMub.le_sourceBound_one_iff`, `QubitMub.lt_criticalOverlap`, `QubitMub.criticalOverlap_bounds`, `QubitMub.exists_sourceBound_gt`, `QubitMub.exists_sourceBound_lt`, `QubitMub.sourceBound_den_pos` |
| `lem:corr` | `QubitMub.jointlyMeasurable_of_correction`, `QubitMub.form_cell`, `QubitMub.sum_cell_right`, `QubitMub.sum_cell_left` |
| `lem:matching` | `QubitMub.jointlyMeasurable_of_matching`, `QubitMub.matched_cell`, `QubitMub.bessel` |
| `lem:one` | `QubitMub.jointlyMeasurable_of_onePivot`, `QubitMub.one_pivot_row` |
| `lem:two` | `QubitMub.jointlyMeasurable_of_twoPivots`, `QubitMub.two_pivot_cell`, `QubitMub.two_pivot_row`, `QubitMub.two_pivot_small`, `QubitMub.two_pivot_ge` |
| `lem:third` | `QubitMub.third_bound`, `QubitMub.third_bound_num`, `QubitMub.normSq_minor` |
| `lem:alpha` | `QubitMub.jointlyMeasurable_of_diagLarge`, `QubitMub.jointlyMeasurable_of_threeLarge`, `QubitMub.jointlyMeasurable_of_diagTwo`, `QubitMub.jointlyMeasurable_of_alpha`, `QubitMub.three_pivot_cell`, `QubitMub.alpha_cell` |
| `lem:rays` | `QubitMub.jointlyMeasurable_of_rays`, `QubitMub.planeVec`, `QubitMub.corr`, `QubitMub.weighted_row_cell`, `QubitMub.weighted_col_cell`, `QubitMub.weighted_pivot_cell`, `QubitMub.lagrange` |
| `lem:phase` | `QubitMub.phase_bound`, `QubitMub.corner`, `QubitMub.corner_bound` |
| `prop:onelarge` | `QubitMub.jointlyMeasurable_of_atMostOneLarge`, `QubitMub.jointlyMeasurable_of_pivot`, `QubitMub.pivot_bound`, `QubitMub.row_bound`, `QubitMub.sqrt_bound`, `QubitMub.cell_bound` |
| `prop:beta` | `QubitMub.jointlyMeasurable_of_beta`, `QubitMub.jointlyMeasurable_of_betaCorner`, `QubitMub.RayConditions`, `QubitMub.one_weight`, `QubitMub.two_weights`, `QubitMub.rayConditions_one`, `QubitMub.rayConditions_two` |
| `lem:dual` (known) | `QubitMub.weak_duality`, `QubitMub.le_of_jointlyMeasurable` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, bases, measurements, joint measurability, depolarised families, robustness, pair qMUB | `QubitMub.Bases`, `QubitMub.measurement`, `QubitMub.JointlyMeasurable`, `QubitMub.depolarise`, `QubitMub.robustness`, `QubitMub.qMUBValue`, `QubitMub.qMUBMatrix`, `QubitMub.IsQMUB` |
| Section 1, families of rank-one projections are the measurements of bases | `QubitMub.exists_basis_of_projections`, `QubitMub.measurement_projection`, `QubitMub.le_robustness_of_projections` |
| Section 1, the trace of `A_i` is one, the literal pair (78) | `QubitMub.trace_measurement`, `QubitMub.isQMUB_basisFun` |
| Section 1, after the first theorem | `QubitMub.robustness_le_of_isQMUB`, `QubitMub.robustness_self`, `QubitMub.qMUBValue_lt_one` |
| Section 1, after the second theorem | `QubitMub.not_class_of_square` |
| Section 2, forms in two variables, no large overlap (known), rows and columns | `QubitMub.form_nonneg`, `QubitMub.jointlyMeasurable_of_small`, `QubitMub.sum_normSq_overlap`, `QubitMub.sum_normSq_overlap'` |
| Section 2, pivots | `QubitMub.jointlyMeasurable_of_pivots` |
| Section 3, the neighbours of the larger overlap | `QubitMub.overlap_le_of_le`, `QubitMub.overlap_le_of_le'` |
| Section 4, cofactors | `QubitMub.normSq_adjugate` |
| Section 6, certificates | `QubitMub.certPoly_nonneg`, `QubitMub.two_pivot_poly`, `QubitMub.three_pivot_poly`, `QubitMub.alpha_poly`, `QubitMub.sqrt_bound` |

The other certificates of Section 6 are private: `mixA1`, `mixB1`, `mixB2` (`Two.lean`, used in
`two_pivot_row`), and `row1` to `row4`, `colAa` to `colEb`, `piv1` to `piv3` (`BetaNumbers.lean`, used in
`rayConditions_one` and `rayConditions_two`).

Not used in the note: `QubitMub.atMostOneLarge_isLeast` (the least robustness of the pairs with at most
one overlap above `1/√2`), `QubitMub.jointlyMeasurable_of_card` (at least three overlaps above `1/√2`),
`QubitMub.sourceBound_one`, `QubitMub.sum_depolarise`, `QubitMub.jointlyMeasurable_zero`,
`QubitMub.jointlyMeasurable_mono`, `QubitMub.jointlyMeasurable_self`,
`QubitMub.overlap_of_jointlyMeasurable_one` (consistency of the definitions), and the pairs of bases
`QubitMub.exists_oneLarge`, `QubitMub.exists_twoLarge`, `QubitMub.exists_threeLarge`,
`QubitMub.exists_oneLarge_four`, `QubitMub.exists_twoLarge_five`.

Here `p_ij = |⟨a_i, b_j⟩|^2`. Up to a normalisation the parent family is
`(1 - C_j) A_i + (1 - R_i) B_j + g (A_i B_j + B_j A_i) + M_ij 1`, with nonnegative weights `M` on a
partial matching of large overlaps, `R_i` and `C_j` its row and column sums,
`g = √2 + (1/2) ∑ M_ij`, and in two regions (at most one overlap above `1/√2`; two overlaps above
`1/√2` with an adjacent `p_ij ≥ 93/200`) four rank-one operators more, which do not change the
marginals.

Known from the source and not claimed as new: dimension two (Section IV.B of the source) and the value of the pair qMUB
((80) of the source; Theorem `thm:three`(b) proves it again).

Argued in the note from the bound (C12) of the source, outside Lean, and not claimed as new: the pairs without large
overlaps, the pairs of the two classes which satisfy the condition of `prop:source`(a), and some pairs of `C^3` (large
overlaps close to `1`); Lean checks only the condition on the right-hand side of (C12) (`QubitMub.le_sourceBound_iff`).

Not claimed in Lean:

* the remarks of the note; in particular that (C12) is a lower bound for the robustness;
* the conjecture in dimension four and higher, except for the pairs of `StatementEvery` (and of the
  lemmas of the note);
* the value of the pair qMUB for `d ≥ 4` (this pair is in neither class of `StatementEvery`);
* the conjectures of the source for the other robustnesses;
* uniqueness of the minimiser, and attainment of the supremum for pairs which are not qMUB;
* any statement about the literature.
