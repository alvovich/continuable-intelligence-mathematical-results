# Zaremba's conjecture for the powers of ten

This Lean project accompanies the note "Zaremba's conjecture for the powers of ten" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ZarembaTen.lean`; the definitions and the statements are in
`ZarembaTen/Statement.lean`.

## Formal scope

`quotients a q`: the partial quotients of `a / q` for `0 ≤ a < q`, by the Euclidean algorithm. `IsZaremba A q`: some `a < q`, coprime to `q`, has partial
quotients at most `A`. `Statement`: `10 ^ n` for `n ≥ 1`; `StatementDouble`: `2 * 10 ^ n`; both with the constant five. The base words are in
`Certificates.lean`; they are checked by the multiplication of matrices. No axioms beyond `propext`, `Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ZarembaTen.main`, `ZarembaTen.Statement`, `ZarembaTen.pairs` |
| `thm:double` | `ZarembaTen.main_double`, `ZarembaTen.StatementDouble` |
| `lem:words` | `ZarembaTen.mat`, `ZarembaTen.mat_append`, `ZarembaTen.mat_reverse`, `ZarembaTen.mat_den`, `ZarembaTen.coprime_word`, `ZarembaTen.quotients_word`, `ZarembaTen.isZaremba_word` |
| `lem:entries` | `ZarembaTen.fold_entries`, `ZarembaTen.fold` |
| `lem:fold` | `ZarembaTen.fold_word`, `ZarembaTen.fold_one`, `ZarembaTen.StartA`, `ZarembaTen.StartB`, `ZarembaTen.EndA`, `ZarembaTen.EndB` |
| `lem:pair` | `ZarembaTen.Pair`, `ZarembaTen.Pair.one`, `ZarembaTen.Pair.int`, `ZarembaTen.Pair.half`, `ZarembaTen.pair_straight`, `ZarembaTen.pair_cross` |
| `lem:base` | `ZarembaTen.pair_2000`, `ZarembaTen.pair_10000`, `ZarembaTen.pair_20000`, `ZarembaTen.pair_100000`, `ZarembaTen.pair_200000`, `ZarembaTen.pair_1000000`, `ZarembaTen.pair_2000000` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 3, the denominator of a pair | `ZarembaTen.Pair.isZaremba` |

Not claimed in Lean: statements about the literature.
