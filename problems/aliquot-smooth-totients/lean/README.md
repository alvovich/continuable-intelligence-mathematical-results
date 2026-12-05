# Sums of proper divisors that are smooth totients

This Lean project accompanies the note "Sums of proper divisors that are smooth totients" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `AliquotSmooth.lean`; the definitions and the statement are in
`AliquotSmooth/Statement.lean`.

## Formal scope

`aliquot n`: the sum of the proper divisors of `n` (so `aliquot 0 = 0`). `smoothTotients η`: the
set `𝒜_η` of the note, the values `Nat.totient M` with `0 < M` and every prime factor of `M` at most
`(Nat.totient M) ^ η`. `Statement`: for every `κ > 0` there are `η > 0` and `N₀` with
`#{n ∈ range N | aliquot n ∈ smoothTotients η} ≤ κ N` for all `N ≥ N₀`; the count includes
`n = 0`. No axioms beyond `propext`, `Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `AliquotSmooth.main`, `AliquotSmooth.Statement`, `AliquotSmooth.main_le`, `AliquotSmooth.card_le_pieces`, `AliquotSmooth.smooth_le`, `AliquotSmooth.rest_le`, `AliquotSmooth.length_le`, `AliquotSmooth.natLog_le`, `AliquotSmooth.card_multiples_le`, `AliquotSmooth.card_sq_div_le`, `AliquotSmooth.sum_inv_sq_le`, `AliquotSmooth.card_two_pow_mul_le`, `AliquotSmooth.aliquot_le`, `AliquotSmooth.one_le_aliquot`, `AliquotSmooth.topPrime` |
| `lem:arith` | `AliquotSmooth.aliquot_mul_prime`, `AliquotSmooth.two_pow_dvd_sigma`, `AliquotSmooth.two_pow_dvd_totient`, `AliquotSmooth.not_dvd_aliquot`, `AliquotSmooth.card_oddPrimes_le`, `AliquotSmooth.aliquot_two_pow_mul`, `AliquotSmooth.sigma_mul`, `AliquotSmooth.sigma_prime`, `AliquotSmooth.sigma_two_pow`, `AliquotSmooth.simplePrimes`, `AliquotSmooth.oddPrimes` |
| `lem:smooth` | `AliquotSmooth.card_smooth_le`, `AliquotSmooth.sum_log_smooth`, `AliquotSmooth.sum_log_div_le`, `AliquotSmooth.sum_div_log_le`, `AliquotSmooth.sum_log_le`, `AliquotSmooth.sum_inv_pow_le`, `AliquotSmooth.log_eq_sum`, `AliquotSmooth.smoothBelow` |
| `lem:primes` | `AliquotSmooth.card_primesLE_le`, `AliquotSmooth.card_primes_le` |
| `lem:blocks` | `AliquotSmooth.card_no_simple`, `AliquotSmooth.card_no_simple_le`, `AliquotSmooth.prod_le_exp`, `AliquotSmooth.exists_block`, `AliquotSmooth.density_few_simple`, `AliquotSmooth.simple_iff`, `AliquotSmooth.card_not_simple`, `AliquotSmooth.card_class`, `AliquotSmooth.card_class_le` |
| `lem:count` | `AliquotSmooth.le_two_pow_mul_totient`, `AliquotSmooth.card_built_le`, `AliquotSmooth.mem_built`, `AliquotSmooth.blocks`, `AliquotSmooth.built` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the hypothesis `κ > 0` is satisfiable | `AliquotSmooth.witness` |
| Remark after Theorem 1: for odd `m`, `2^(j+1) ∣ σ(m)` outside a set of density `0`, from Lemma 2(2) and Lemma 5 | `AliquotSmooth.density_odd_not_dvd_sigma`, `AliquotSmooth.card_odd_not_dvd_sigma_le`, `AliquotSmooth.card_odd_not_dvd_sigma_le_witness`, `AliquotSmooth.card_simplePrimes_le_of_not_dvd` |

## Outside the Lean project

### Cited from the literature
* The conjecture of Erdős, Granville, Pomerance and Spiro (cited, not read; as stated in Conjecture 1.1 of Pollack, Pomerance and
  Thompson, "Divisor-sum fibers") quoted in the remark after Theorem 1.
* The theorem of Pollack, Pomerance and Thompson (Theorem 1.2 of "Divisor-sum fibers") quoted in the remark after Theorem 1.
* The lemma of Pollack and Pomerance that a fixed integer `a` divides `σ(n)` outside a set of density `0`, quoted in the remark
  after Theorem 1.
### Argued in the note
* Our derivation of Theorem 1 from Theorem 1.2 of Pollack, Pomerance and Thompson together with Lemmas 2, 5 and 6 (remark
  after Theorem 1); their theorem rests on Ford's theorem on integers with a divisor in an interval.

### Reading of the source
* The description, in the remark after Theorem 1, of the proof as the easy range of the fibre argument of Pollack, Pomerance and
  Thompson.

### Scope
* Density `0` of `s⁻¹(𝒜_η)` for a fixed `η` is the next question; the theorem gives upper density at most `κ` for `η ≤ η(κ)`.
