# The right exponent for cyclic projections between sets defined by convex polynomials

This Lean project accompanies the note of the same title by SOTA PROJECT. The question is from
J. M. Borwein, G. Li and L. Yao, arXiv:1304.7965v2, "Conclusion and Open Questions".

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `APQuadratic.lean`.

| Module | Content |
| --- | --- |
| `APQuadratic.Statement` | the classes of sets, nearest points, cyclic projections, valid exponents, the four statements |
| `APQuadratic.Poly` | convex functions that are polynomials on lines, their zeros |
| `APQuadratic.Convex` | the theorem of the alternative, the Slater case |
| `APQuadratic.Bound` | the error bound and the Hölder regularity |
| `APQuadratic.Basic` | the classes of sets as sets of these functions, nearest points |
| `APQuadratic.Upper` | the exponent is valid |
| `APQuadratic.Scalar`, `APQuadratic.Geometry`, `APQuadratic.Rate` | the slow example |
| `APQuadratic.Main` | the theorems on cyclic projections |
| `APQuadratic.ErrorExponent` | the best possible exponent of local error bounds |
| `APQuadratic.Line` | dimension one |
| `APQuadratic.Sanity` | existence of cyclic projections, dimension two |

## Formal scope

`APQuadratic.main` proves `Statement`, `APQuadratic.main_degree` proves `StatementDegree`, `APQuadratic.main_exact` proves `StatementExact` and `APQuadratic.main_error` proves `StatementErrorBound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `APQuadratic.main` |
| `thm:degree` | `APQuadratic.main_degree` |
| `thm:exact` | `APQuadratic.main_exact`, `APQuadratic.exact_rate` |
| `thm:error` | `APQuadratic.main_error`, `APQuadratic.validErrorExponent_of_le`, `APQuadratic.le_of_validErrorExponent`, `APQuadratic.chain_solution` |
| `lem:pair` | `APQuadratic.le_of_pair`, `APQuadratic.isCyclic_interleave` |
| `lem:base` | `APQuadratic.isNearest_base` |
| `lem:curve` | `APQuadratic.isNearest_curve`, `APQuadratic.mu_nonneg_of`, `APQuadratic.sum_multipliers`, `APQuadratic.isNearest_of_inner`, `APQuadratic.pow_tangent` |
| `lem:step` | `APQuadratic.exists_step`, `APQuadratic.mu_succ_le` |
| `lem:bounds` | `APQuadratic.step_bounds`, `APQuadratic.mu_le`, `APQuadratic.mu_later_le`, `APQuadratic.expo_add`, `APQuadratic.one_add_pow_le` |
| `lem:rate` | `APQuadratic.rate_step` |
| `lem:power` | `APQuadratic.power_law` |
| `lem:even` | `APQuadratic.IsCP.even`, `APQuadratic.IsCP.add_le` |
| `lem:alternative` | `APQuadratic.alternative` |
| `lem:multipliers` | `APQuadratic.exists_multipliers` |
| `lem:growth` | `APQuadratic.poly_growth` |
| `prop:zeros` | `APQuadratic.exists_zero_subspace` |
| `prop:error` | `APQuadratic.errorBound`, `APQuadratic.ErrorBound`, `APQuadratic.ErrorBound.drop`, `APQuadratic.slater_bound`, `APQuadratic.affine_bound`, `APQuadratic.exists_ker_functional` |
| `prop:holder` | `APQuadratic.exists_regularity`, `APQuadratic.holder`, `APQuadratic.exists_lipschitz` |
| `lem:recursion` | `APQuadratic.recursion_bound` |
| `prop:valid` | `APQuadratic.valid_exponent`, `APQuadratic.IsNearest.fejer` |
| `prop:line` | `APQuadratic.dimension_one`, `APQuadratic.valid_dimension_one` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, nearest points, cyclic projections, the classes, valid exponents | `APQuadratic.IsNearest`, `APQuadratic.IsCyclic`, `APQuadratic.IsConvexQuadraticSet`, `APQuadratic.IsConvexPolynomialSet`, `APQuadratic.ValidExponent`, `APQuadratic.ValidErrorExponent` |
| Section 1, closed, convex, nearest points, dimension two, smaller exponents | `APQuadratic.IsCPSet.convex`, `APQuadratic.IsCPSet.isClosed`, `APQuadratic.IsNearest.unique`, `APQuadratic.exists_isNearest`, `APQuadratic.exists_isCyclic`, `APQuadratic.right_exponent_two`, `APQuadratic.ValidExponent.mono` |
| Section 2, the sets and their intersection, the points | `APQuadratic.setA`, `APQuadratic.setB`, `APQuadratic.isConvexPolynomialSet_setA`, `APQuadratic.isConvexPolynomialSet_setB`, `APQuadratic.isConvexQuadraticSet_setA`, `APQuadratic.isConvexQuadraticSet_setB`, `APQuadratic.inter_eq`, `APQuadratic.curve_mem`, `APQuadratic.base_mem` |
| Section 2, the multipliers (from the last one downwards) | `APQuadratic.mu` |
| Section 3, the sequence of parameters, the norms | `APQuadratic.exists_parameters`, `APQuadratic.exists_start`, `APQuadratic.corr`, `APQuadratic.le_norm_base`, `APQuadratic.norm_base_le` |
| Section 4, functions of degree at most d, examples, restrictions, combinations | `APQuadratic.IsCP`, `APQuadratic.IsConvexPolynomialSet.isCPSet`, `APQuadratic.IsConvexQuadraticSet.isCPSet`, `APQuadratic.IsCP.restrict`, `APQuadratic.IsCP.sum` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the first remark of Section 1: the rate and the local error bound of Borwein, Li and Yao and their example,
  which they say is partially inspired by Kollár (cited, not read); the exact rates of Ochiai, Sekiguchi and Waki; the rate of
  Drusvyatskiy, Li and Wolkowicz deduced from the error bound of Sturm (cited, not read; as reported by Ochiai, Sekiguchi and Waki,
  arXiv:2401.02084); the optimality of that error bound by an example of Sturm (cited, not read; as reported by Pataki,
  arXiv:2607.12942); the error bounds of Wang and Pang and of Yang (cited, not read; as reported in the survey of Nguyen,
  arXiv:1704.06938); the chain example of Li, Mordukhovich, Nghia and Pham.
* The questions quoted in the remark of Section 6: the rate of the Douglas-Rachford algorithm asked by the source, and the question
  of Ochiai, Sekiguchi and Waki on affine subspaces.

### Reading of the source
* That "the right exponent" of the source means the largest exponent valid for all sets of the class.
* The attributions in the first remark of Section 1: the case `n = 2` of the slow example is an example of the source, and the rate
  from a Hölder regularity of exponent `τ` is in the source.
* That the chain example of Li, Mordukhovich, Nghia and Pham is of the same kind as the chain of the note (first remark of
  Section 1).

### Scope
* Other algorithms and explicit constants are the next questions, stated in "Scope and further questions".

### Argued in the note
* The valid exponent `1/(2^(n+2) - 2)` for convex quadratic sets obtained in the first remark of Section 1 from the error bound of
  Wang and Pang with the argument of the source; the exponent itself is smaller than that of Theorem 1, so its validity follows
  in Lean from `APQuadratic.main` and `APQuadratic.ValidExponent.mono`, while the route through the error bound of Wang and Pang
  is the remark's own.
