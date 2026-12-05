# An inclusion-exclusion bound for systems of congruences

This Lean project accompanies the note "An inclusion-exclusion bound for systems of congruences" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CoprimeDensity.lean`; the definitions and the statements are in
`CoprimeDensity/Statement.lean`.

## Formal scope

`coprimeSum M k` is `S_k(M)`, `bound M` is `B(M)`, `density M r` is the density of the integers in at least one of the classes `r m` modulo
`m`, `m ∈ M`. `StatementSeven`: the bound holds if the least common multiple of the moduli has at most seven prime factors.
`StatementEight`: the bound fails for a system whose moduli have the prime factors `2, 3, 5, 7, 11, 13, 17, 19`. `StatementCovering`: the bound takes
arbitrarily small values for systems that cover all integers. No axioms beyond `propext`, `Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:seven` | `CoprimeDensity.main_seven`, `CoprimeDensity.StatementSeven`, `CoprimeDensity.trunc_three_le_uncovered`, `CoprimeDensity.exists_primes` |
| `thm:eight` | `CoprimeDensity.main_eight`, `CoprimeDensity.StatementEight`, `CoprimeDensity.sum_odd`, `CoprimeDensity.pairs_odd`, `CoprimeDensity.triples_odd`, `CoprimeDensity.sum_even_moduli`, `CoprimeDensity.trunc_eight`, `CoprimeDensity.primeFactors_eight`, `CoprimeDensity.dvd_of_uncovered`, `CoprimeDensity.uncovered_le` |
| `thm:covering` | `CoprimeDensity.main_covering`, `CoprimeDensity.StatementCovering`, `CoprimeDensity.bound_union`, `CoprimeDensity.covered` |
| `lem:rec` | `CoprimeDensity.trunc_insert`, `CoprimeDensity.full_insert`, `CoprimeDensity.uncovered_insert`, `CoprimeDensity.pivot`, `CoprimeDensity.pivot_le`, `CoprimeDensity.coprimeSum_insert`, `CoprimeDensity.card_class` |
| `lem:tail` | `CoprimeDensity.succ_mul_coprimeSum_le`, `CoprimeDensity.trunc_three_le_full` |
| `lem:shearer` | `CoprimeDensity.ratio`, `CoprimeDensity.shearer`, `CoprimeDensity.full_le` |
| `lem:region` | `CoprimeDensity.region_of_sum_lt`, `CoprimeDensity.region_union` |
| `lem:weights` | `CoprimeDensity.weight_le_prod`, `CoprimeDensity.weight_le`, `CoprimeDensity.sum_le` |
| `lem:five` | `CoprimeDensity.trunc_two_nonneg`, `CoprimeDensity.quad_nonneg`, `CoprimeDensity.last_step`, `CoprimeDensity.eliminate`, `CoprimeDensity.pairSum_insert` |
| `lem:case` | `CoprimeDensity.trunc_three_nonpos`, `CoprimeDensity.trunc_two_nonneg_of_omit`, `CoprimeDensity.sum_le_five`, `CoprimeDensity.weight_powers_le` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the last sentence of Theorem 1.9 for at most seven primes | `CoprimeDensity.density_lt_one` |
| Section 2, `B(M) = 1 - J_3(M)` and `δ = 1 - U(M)` | `CoprimeDensity.bound_eq`, `CoprimeDensity.density_eq` |
| Section 3, the primes and the first seven primes, the set `V` | `CoprimeDensity.firstPrimes_le`, `CoprimeDensity.region_rest` |
| Section 3, coprime pairs and supports | `CoprimeDensity.coprime_iff_disjoint`, `CoprimeDensity.two_mul_coprimeSum`, `CoprimeDensity.pairs_weight` |

## Outside the Lean project

### Cited from the literature
* Section 1: Theorem 1.9 and Problem 4 of Harrington, Klein, Lowrance and Trifonov (arXiv:2605.18644v1).
* The remark after `thm:covering`: Proposition 3.7 of Schroeder (the system of 75 moduli and its structure) and his
  Theorem 3.2; the note of Harrington, Klein, Lowrance and Trifonov that their proof works for any three primes and the
  last sentence of their Theorem 1.9; the lemma of Shearer in the form of Scott and Sokal (cited, not read; read as Theorem 3.2
  of Schroeder); the papers of Schroeder on systems with odd moduli (cited, not read).

### Scope
* Sets of eight primes other than `2, 3, 5, 7, 11, 13, 17, 19` are the next question.

### Argued in the note
* The remark after `thm:covering`: a set of moduli with many prime factors can still satisfy the bound.
* The remark after `thm:covering`: the examples of the note are unions of two sets such that the elements of different
  sets are coprime.
