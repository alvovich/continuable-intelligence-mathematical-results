# The minimum of cosine sums with structured frequencies

This Lean project accompanies the note "The minimum of cosine sums with structured frequencies" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ChowlaDoubling.lean`; the definitions and the statements are in
`ChowlaDoubling/Statement.lean`.

## Formal scope

`cosSum A x` is the sum of `cos (2 π a x)` over `a ∈ A`. `A + A` is the set of the sums of two elements,
`A.addEnergy A` the number of quadruples `(a, b, a', b')` in `A` with `a + b = a' + b'`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ChowlaDoubling.main`, `ChowlaDoubling.Statement` |
| `thm:energy` | `ChowlaDoubling.main_energy`, `ChowlaDoubling.StatementEnergy`, `ChowlaDoubling.main_triples`, `ChowlaDoubling.StatementTriples` |
| `thm:interval` | `ChowlaDoubling.main_interval`, `ChowlaDoubling.StatementInterval` |
| `lem:lattice` | `ChowlaDoubling.lattice` |
| `lem:core` | `ChowlaDoubling.Smoothing.core`, `ChowlaDoubling.Smoothing` |
| `lem:kernel` | `ChowlaDoubling.smoothing_ker`, `ChowlaDoubling.ker`, `ChowlaDoubling.phi`, `ChowlaDoubling.phi_nonneg`, `ChowlaDoubling.phi_le_one` |
| `lem:growth` | `ChowlaDoubling.exists_growth`, `ChowlaDoubling.card_nsmul_le` |
| `lem:weights` | `ChowlaDoubling.phi_ge`, `ChowlaDoubling.phi_eq_zero` |
| `lem:scale` | `ChowlaDoubling.exists_scale` |
| `lem:bsg` | `ChowlaDoubling.exists_part` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, the projection | `ChowlaDoubling.proj`, `ChowlaDoubling.proj_eq_conv`, `ChowlaDoubling.proj_tp`, `ChowlaDoubling.integral_sub_proj_sq`, `ChowlaDoubling.nonneg_of_floor` |
| Section 2, `2 f_A` as the sum of the characters | `ChowlaDoubling.ev_freq`, `ChowlaDoubling.floor_of_not` |
| Section 2, proof of `lem:core` | `ChowlaDoubling.Smoothing.ev_eq`, `ChowlaDoubling.Smoothing.floor`, `ChowlaDoubling.integral_abs_le`, `ChowlaDoubling.exists_half`, `ChowlaDoubling.abs_ev_sub_le`, `ChowlaDoubling.Smoothing.half_le`, `ChowlaDoubling.Smoothing.modulus`, `ChowlaDoubling.Smoothing.near`, `ChowlaDoubling.pointwise`, `ChowlaDoubling.sq_integral_le` |
| Section 2, the interval | `ChowlaDoubling.phi_interval` |
| Section 3, proof of `lem:scale` | `ChowlaDoubling.card_insert_add_le`, `ChowlaDoubling.exists_stable`, `ChowlaDoubling.exists_regular` |
| Section 4, proof of `lem:bsg` | `ChowlaDoubling.near`, `ChowlaDoubling.into`, `ChowlaDoubling.bad`, `ChowlaDoubling.sum_bad_le`, `ChowlaDoubling.exists_pivot`, `ChowlaDoubling.card_quads_ge` |
| Section 4, proof of `thm:energy` | `ChowlaDoubling.main_near`, `ChowlaDoubling.addEnergy_eq_sum`, `ChowlaDoubling.card_reps_le`, `ChowlaDoubling.popular` |

`ev A 1` is the sum of the characters with frequencies in `A ∪ -A` and `ev A φ` its smoothing; `freq A` is
the set `A` as a set of integers.

## Outside the Lean project

### Cited from the literature
* The remark after Theorem 3: Chowla's conjecture (Chowla 1965, cited, not read, as quoted by Bedert,
  arXiv:2509.05260v3, p. 1; Problem 510 on erdosproblems.com), Theorems 1.1 and 1.3 of Shankar (arXiv:2611.11144),
  Proposition 9.7 and Remark 9.8 of Bu, Khan, Yi, Jha, Chandupatla and Nagpal (arXiv:2610.17160), Theorem 2 of
  Kolountzakis, the bound of Sanders for symmetric subsets of `Z/pZ` and his remark that `c = 1/3` can be arranged,
  and the exponent `1/4` of Yip (arXiv:2610.01657) for graphs.
* The proof of Lemma 10: the argument of Gowers for the theorem of Balog and Szemerédi (Gowers 1998, Balog and
  Szemerédi 1994, both cited, not read); the note writes the argument out, and `ChowlaDoubling.exists_part` checks it.

### Argued in the note
* The remark after Theorem 3: the bound `|A|^{1/3}` for `A ⊂ [1, 2|A|]` when `p = 4|A| + 1` is a prime (from the
  assertion of Sanders: `A`, `-A` and `0` give `(p+1)/2` residues), and the range `2|A| ≤ N ≤ |A|^{5/4}` in which
  Theorem 3 says most (its bound `(|A|^2/N)^{1/3}` against `|A|^{1/4}` and against the linear bound of Kolountzakis).

### Reading of the source
* The remark after Theorem 3: that the hypothesis of Theorem 1.3 of Shankar is, up to the value of `δ`, the second
  hypothesis of Theorem 2.

### Scope
* The exponent `1/2` for the sets of the three theorems is the next question; Theorems 1 and 2 give the
  exponent `1/3`, and Theorem 3 gives `(|A|^2/N)^{1/3}`. For all sets a counterexample to Chowla's conjecture
  is claimed in the manuscript cited in the note, with a Lean project (github.com/shengtongz/chowla-cosine-counterexample,
  commit 23b05e1, not built here); erdosproblems.com/510 records the answer as no since 27 November 2026.
