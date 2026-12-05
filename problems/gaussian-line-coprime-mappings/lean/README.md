# Coprime mappings between long intervals on Gaussian lines

This Lean project accompanies the note "Coprime mappings between long intervals on Gaussian lines" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `GaussianLine.lean`; the definitions and the statement are in
`GaussianLine/Statement.lean`.

## Formal scope

`pt α₀ δ k` is the Gaussian integer `α₀ + δ k`, `segment α₀ δ k n` is the interval of the `n` Gaussian
integers with indices `k, ..., k + n - 1`, and `lineDet α₀ δ` is the determinant of the line. A coprime
mapping is a bijection of two segments with `IsCoprime α (f α)` in `GaussianInt`. The conditions are
`IsCoprime δ.re δ.im`, `IsCoprime α₀ δ` (the line is primitive) and `lineDet α₀ δ ≠ 0`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `GaussianLine.main`, `GaussianLine.Statement` |
| `prop:axis` | `GaussianLine.nonprimitive_fails`, `GaussianLine.axis_fails`, `GaussianLine.lineDet_axis`, `GaussianLine.bound_iff` |
| `lem:reduce` | `GaussianLine.coprime_of_diff`, `GaussianLine.not_dvd_Q`, `GaussianLine.exists_classes` |
| `lem:descent` | `GaussianLine.Good.descent` |
| `lem:dense` | `GaussianLine.exists_pow_mul_pow` |
| `lem:base` | `GaussianLine.good_of_base` |
| `lem:hall` | `GaussianLine.hall_of_degrees` |
| `lem:degree` | `GaussianLine.degree_bound`, `GaussianLine.sieve` |
| `lem:moments` | `GaussianLine.moment_gain`, `GaussianLine.moment_omega`, `GaussianLine.moment_recip` |
| `lem:few` | `GaussianLine.few_small_degrees` |
| `lem:windows` | `GaussianLine.good_of_windows` |
| `lem:scale` | `GaussianLine.exists_scale` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, all Gaussian integers of the line, primitive lines, change of the base point, lines with `Δ = 0` | `GaussianLine.line_points`, `GaussianLine.primitive_iff`, `GaussianLine.segment_shift`, `GaussianLine.det_zero` |
| Section 2, inert numbers | `GaussianLine.IsInert`, `GaussianLine.IsInert.odd`, `GaussianLine.IsInert.shift`, `GaussianLine.exists_inert_prime` |
| Section 2, good lengths and the injectivity of the indexing | `GaussianLine.Good`, `GaussianLine.pt_injective`, `GaussianLine.Good.mapping` |
| Section 3, proof of `lem:moments` | `GaussianLine.card_marked`, `GaussianLine.gain_eq`, `GaussianLine.numClass_mul_gain`, `GaussianLine.factor_le`, `GaussianLine.prod_le`, `GaussianLine.prod_gain_le`, `GaussianLine.sum_inv_sq_le` |
| Section 4, proof of `lem:windows` | `GaussianLine.exists_marked`, `GaussianLine.one_side`, `GaussianLine.match_prog`, `GaussianLine.glue` |
| Section 4, proof of the theorem | `GaussianLine.numeric`, `GaussianLine.exists_base` |

## Outside the Lean project

### Cited from the literature
* The conjecture of Carlos, Iwanojko, Keller and Robertson (Integers 23 (2023), #A66) and its Conjecture 1 on
  explicit values of `B_L`; their Theorem 5 and Theorem 9; the results of Pomerance and Selfridge on intervals
  of positive integers (remark after `prop:axis`).

### Reading of the source
* That the conjecture is stated in the abstract of that paper for the lines on which coprime mappings do not
  exist for all `n` and in its introduction for all Gaussian lines, that its lines are primitive from its
  Section 2 on, and that its Section 4 excludes the real and the imaginary line (remark after `prop:axis`).
* The attribution of the method of the note to Pomerance, after Bohman and Peng and Pomerance and Selfridge, and of
  the descent `lem:descent` to the induction step of Carlos, Iwanojko, Keller and Robertson (Section 1); all four
  works read.
