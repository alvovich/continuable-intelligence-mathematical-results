# Two-paving of zero-diagonal Hermitian matrices

This Lean project accompanies the note "Two-paving of zero-diagonal Hermitian matrices: the attainment question of
Weiss and Zarikian" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TwoPaving.lean`. The main theorem is `TwoPaving.main`, of type `TwoPaving.Statement`; the
definitions and the statement are in `TwoPaving/Statement.lean`.

## Formal scope

`compress A S` is the principal submatrix `A_S`, `beta₂ A` is the minimum over the sets `S` of indices of
`max ‖A_S‖ ‖A_{Sᶜ}‖ / ‖A‖`, and all norms are operator norms on Euclidean spaces. `Statement` says:

1. for every nonzero Hermitian matrix with zero diagonal there is `S` with `‖A_S‖ < ‖A‖` and `‖A_{Sᶜ}‖ < ‖A‖`;
2. there are no `n` and nonzero Hermitian `A` of order `n` with zero diagonal and `beta₂ A = 1`;
3. for every order `n` there is `c < 1` with `beta₂ A ≤ c` for all these `A`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TwoPaving.main`, `TwoPaving.exists_paving`, `TwoPaving.beta₂_lt_one`, `TwoPaving.exists_bound` |
| `thm:pos` | `TwoPaving.exists_paving_of_posSemidef`, `TwoPaving.exists_paving_of_diag_le_half` |
| `prop:simplex` | `TwoPaving.simplexProjection_isHermitian`, `TwoPaving.simplexProjection_mul_self`, `TwoPaving.simplexProjection_no_paving` |
| `lem:rado` | `TwoPaving.rado`, `TwoPaving.exists_erase` |
| `thm:rh` (one implication) | `TwoPaving.radoHorn` |
| `lem:trace` | `TwoPaving.trace_le_rank` |
| `lem:norm` | `TwoPaving.norm_lt_one` |
| `prop:part` | `TwoPaving.exists_partition` |
| `lem:compl` | `TwoPaving.posDef_compl` |
| `prop:refl` | `TwoPaving.exists_partition_reflection` |
| `lem:dil` | `TwoPaving.exists_dilation` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `A_S` and `β₂`, the class | `TwoPaving.compress`, `TwoPaving.beta₂`, `TwoPaving.IsZeroDiagHermitian` |
| Section 1, the supremum of `β₂` over the class | `TwoPaving.sSup_beta₂_lt_one` |
| Section 1, orders zero and one, nonzero matrices of the class | `TwoPaving.eq_zero_of_order_lt_two`, `TwoPaving.exists_zeroDiagHermitian`, `TwoPaving.statement_witness` |
| Section 1, the norms of `A_S` and `P_S A P_S`, `S` the whole index set | `TwoPaving.norm_compress`, `TwoPaving.norm_compress_le`, `TwoPaving.norm_compress_univ` |
| Section 1, both blocks nonempty | `TwoPaving.nontrivial_of_paving` |
| Section 1, properties of `β₂` | `TwoPaving.exists_beta₂_eq`, `TwoPaving.beta₂_le`, `TwoPaving.beta₂_nonneg`, `TwoPaving.beta₂_le_one`, `TwoPaving.beta₂_smul` |
| Section 1, the identity matrix | `TwoPaving.beta₂_one` |
| Section 3, `1 - M` for a contraction `M` | `TwoPaving.posSemidef_one_sub` |
| Section 5, the norm-one form of (a) | `TwoPaving.exists_paving_of_norm_le_one` |
| Section 5, compactness and continuity | `TwoPaving.isCompact_unitMatrices`, `TwoPaving.continuousOn_beta₂` |
| Not used in the text: `β₂ = 0` for the matrix with rows `(0, 1)`, `(1, 0)` | `TwoPaving.beta₂_swap` |

In `TwoPaving.exists_paving_of_posSemidef` the condition on the diagonal is written `r * T_ii ≤ r - 1`. Colourings are maps to `Fin r`, in `prop:refl` to `Fin 2`.

Not claimed in Lean:

* an explicit value of `c` in item 3, or its behaviour in `n`;
* constants for a given order in the paving of positive contractions (`thm:pos`); bounds uniform in the order, in particular uniform two-pavings of positive contractions with diagonal below `1 / 2`;
* triangular matrices (Weiss and Zarikian, Remark 1.4.6 (3)) and pavings into three or more sets of matrices that are
  not Hermitian;
* that `1 / 2` is the optimal bound on the diagonal (only that `2 / 3` is too large); this is known, see the second part
  of Theorem 11 cited below;
* any statement about the literature.

Closest predecessor: P. Casazza, D. Edidin, D. Kalra, V. Paulsen, Projections and the Kadison-Singer problem, Oper.
Matrices 1(3) (2007), Theorem 11 (arXiv:math/0701450): a projection of order `n` with diagonal between `1 / r` and
`1 - 1 / r` is `(r, 1 - ε)`-pavable, with `ε > 0` depending on `n` and `r`, by the theorem of Rado and Horn and
compactness. The note argues (remark "what was known", outside Lean) that with `r = 2`, the dilation in the proof of Theorem 3 of that paper and the complement step
(Bodmann, Casazza, Paulsen, Speegle, arXiv:1004.2446, Corollary 2.4) it implies items 1-3 by a short argument; the question
of Weiss and Zarikian is not mentioned there. `exists_paving_of_posSemidef` is for
positive contractions instead of projections and has no lower bound on the diagonal, but it has no constant `ε`.
The note argues there as well that for projections it is contained in Theorem 3.2 with Propositions 2.2 and 2.3 of
arXiv:1004.2446, and that for positive contractions it follows from them by completing to a Parseval frame. The partition step for projections with diagonal `1 / 2` is already
Proposition 8.4 (with `K = 2`) of P. Casazza, M. Fickus, J. Tremain, E. Weber, arXiv:math/0510024v2.

The sequel D. Schmidt, G. Weiss, V. Zarikian, Paving small matrices and the Kadison-Singer extension problem II, Sci. China
Math. 54 (2011) 2463-2472, was not read (the publisher's version is not openly accessible); it is not known to us whether it treats the question.
