# Linear codes with distance five and covering radius three from three cubic curves

This Lean project accompanies the note "Linear codes with distance five and covering radius three
from three cubic curves" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SmallMaximalSidon.lean`; the definitions and the statements are in
`SmallMaximalSidon/Statement.lean`.

## Formal scope

A code is a subspace of `Fin n → ZMod 2` with `hammingNorm` and `hammingDist` of Mathlib.
`HasMinDist C d` and `HasCoveringRadius C R` are exact (both bounds). `LinearCodeExists n r d R` says
that some code of length `n` has dimension `n - r` (in the form `finrank C + r = n`), minimum
distance `d` and covering radius `R`.

| Note | Lean declarations |
| --- | --- |
| `thm:struik` | `SmallMaximalSidon.main_struik`, `SmallMaximalSidon.StatementStruik` |
| `thm:three` | `SmallMaximalSidon.main_three`, `SmallMaximalSidon.StatementThree` |
| `thm:five` | `SmallMaximalSidon.main_five`, `SmallMaximalSidon.StatementFive` |
| `thm:sidon` | `SmallMaximalSidon.main_sidon`, `SmallMaximalSidon.StatementSidon` |
| `prop:order` | `SmallMaximalSidon.IsMaximalSidon.exists_sum`, `SmallMaximalSidon.IsMaximalSidon.card_le` |
| `lem:sidon` | `SmallMaximalSidon.curves_sidon`, `SmallMaximalSidon.cube_pair`, `SmallMaximalSidon.triple_zero` |
| `lem:fact` | `SmallMaximalSidon.factorisation` |
| `lem:comp` | `SmallMaximalSidon.complement`, `SmallMaximalSidon.artin_or`, `SmallMaximalSidon.no_root` |
| `prop:cover` | `SmallMaximalSidon.curves_cover`, `SmallMaximalSidon.curves_zero`, `SmallMaximalSidon.curves_one`, `SmallMaximalSidon.curves_two`, `SmallMaximalSidon.cube_triple`, `SmallMaximalSidon.isMaximalSidon_of_cover`, `SmallMaximalSidon.ncard_curves` |
| `lem:dict` | `SmallMaximalSidon.code_of_sidon`, `SmallMaximalSidon.code_of_columns` |
| `lem:five` | `SmallMaximalSidon.mixed_list`, `SmallMaximalSidon.five_mixed`, `SmallMaximalSidon.five_single` |
| `lem:golay` | `SmallMaximalSidon.no_short_word`, `SmallMaximalSidon.golay_quotient`, `SmallMaximalSidon.golay_configuration` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the ball of radius three | `SmallMaximalSidon.ball`, `SmallMaximalSidon.ball_eq` |
| Section 1, the limits of the covering densities | `SmallMaximalSidon.density_struik`, `SmallMaximalSidon.density_three`, `SmallMaximalSidon.density_five`, `SmallMaximalSidon.tendsto_density_pow` |
| Section 1, remark: the length `768 * 2^k - 1` | `SmallMaximalSidon.length_five` |
| Section 2, cubing is a bijection | `SmallMaximalSidon.cube_bijective` |
| Section 2, Sidon sets in small groups | `SmallMaximalSidon.IsSidon.card_mul_le`, `SmallMaximalSidon.exists_isMaximalSidon`, `SmallMaximalSidon.small_case` |

`main_struik` answers the question of the cited thesis (Remark 4.29). `main_three` covers one of the
two residue classes asked for in the second source, `main_sidon` three of the six classes of the
third; `main_five` answers no question found in the sources.

Not claimed in Lean: statements about the literature, in particular about the codes of the cited
papers and the uniqueness of the Golay code.
