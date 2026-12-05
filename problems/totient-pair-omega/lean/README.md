# totient-pair-omega

Lean project for an effective bound for the solutions of `φ(n) = φ(n+1)` in terms of `ω(n) + ω(n+1)`: every
solution `n` satisfies `m n ≤ (4m)^(2^(m-1))`, where `m = ω(n) + ω(n+1)`. Theorem 4 of the erdosproblemaday report on
Erdős Problem 1003 (2026-07-28) proves finiteness for every fixed bound on `ω`, qualitatively and ineffectively; the
bound here is explicit. Erdős Problem 1003 remains open.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `TotientOmega.lean`; the statement is in `TotientOmega/Statement.lean`.

## Formal scope

`Statement := ∀ n : ℕ, φ n = φ (n + 1) → (ω n + ω (n + 1)) * n ≤ (4 * (ω n + ω (n + 1))) ^ (2 ^ (ω n + ω (n + 1) - 1))`,
with `φ` the totient `Nat.totient` and `ω` the number of distinct prime factors
(`ArithmeticFunction.cardDistinctFactors`) (Theorem 1 of the note; the bound is ours). `main : Statement`.
`Statement` does not decide `erdos_1003`: it bounds a solution in terms of `ω n + ω (n + 1)` and says nothing about the
existence of solutions with large `ω n + ω (n + 1)`.

Additional theorems: `omega_bound_general` (Theorem 2: for `n ≥ 1`, a solution, and `c ≥ 2 m`, `n ≤ 2 g c (m - 1)`,
where `g c 0 = 2`, `g c (j + 1) = c * g c j ^ 2` and `m = ω n + ω (n + 1)`), its instance `omega_bound`
(`c = 4 m (m + 1)`) and its closed form `omega_closed` (`n ≥ 1`); `bounded_omega_le` (Corollary 3, first sentence:
for every `M`, every solution `n` with `ω n + ω (n + 1) ≤ M` satisfies `n ≤ 2 * g (2 * M) (M - 1)`) and
`finite_bounded_omega` (Corollary 3, second sentence: for every `M` the set of these solutions is finite, derived from
`bounded_omega_le`); `prime_support` (preamble of Section 2: for `n ≥ 1` the prime sets of `n` and `n + 1` are
disjoint, `ω n + ω (n + 1)` is the number of elements of their union, `2` lies in the union, and
`ω n + ω (n + 1) ≥ 1`); `one_sub_prod_le_sum` (Lemma 6) is stated over any linearly ordered field;
`finite_iff_bounded_omega` and
`erdos1003_iff_omegaUnbounded` (Corollary 4), where `erdos1003` is the text of `erdos_1003` of formal-conjectures (commit
8f228f2, Apache-2.0), `Set.Infinite {n | φ n = φ (n + 1)}`, and `OmegaUnbounded` says that for every `M` some solution
has `ω n + ω (n + 1) > M`. The finiteness for every fixed bound and the equivalence were proved before in prose, without
an explicit bound (Theorem 4 of the erdosproblemaday report on Erdős Problem 1003, dated 2026-07-28); they are attributed
in their docstrings. Satisfiability witnesses: `main_witness`, `coprime_totient_ratio_eq_witness`,
`omega_closed_witness`, `witness_one` (the solution `n = 1`), `bounded_omega_le_witness`. No axioms beyond
`propext`, `Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TotientOmega.main`, `TotientOmega.Statement`, `TotientOmega.omega_closed` |
| `thm:general` | `TotientOmega.omega_bound_general`, `TotientOmega.g`, `TotientOmega.omega_eq_card`, `TotientOmega.prime_support`, `TotientOmega.omega_bound` |
| `cor:finite` | `TotientOmega.bounded_omega_le`, `TotientOmega.finite_bounded_omega` |
| `cor:equiv` | `TotientOmega.finite_iff_bounded_omega`, `TotientOmega.erdos1003_iff_omegaUnbounded`, `TotientOmega.erdos1003`, `TotientOmega.OmegaUnbounded` |
| `lem:coprime` | `TotientOmega.coprime_totient_ratio_eq` |
| `lem:product` | `TotientOmega.one_sub_prod_le_sum` |
| `lem:gap` | `TotientOmega.key_gap`, `TotientOmega.totient_prod_primes` |
| `lem:chain` | `TotientOmega.exists_good`, `TotientOmega.chain`, `TotientOmega.g_pos`, `TotientOmega.g_le_succ`, `TotientOmega.g_mono` |
| `lem:closed` | `TotientOmega.g_closed` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2: `n = 1, 3, 15` are solutions with `m = 1, 2, 3`; `0` is not a solution | `TotientOmega.solution_one`, `TotientOmega.solution_three`, `TotientOmega.solution_fifteen`, `TotientOmega.totient_zero_one` |
| Section 2, preamble: for `n ≥ 1`, `P` and `Q` are disjoint, `m` is the number of elements of `S = P ∪ Q`, `2 ∈ S`, `m ≥ 1` | `TotientOmega.prime_support` |
| Satisfiability of the hypotheses | `TotientOmega.main_witness`, `TotientOmega.coprime_totient_ratio_eq_witness`, `TotientOmega.omega_closed_witness`, `TotientOmega.witness_one`, `TotientOmega.bounded_omega_le_witness` |

`Sanity.lean` holds the fixed regression guards `totient_zero_one`, `solution_one`, `solution_three` and
`solution_fifteen`; they are not evidence for any claim.

### Cited from the literature
* The question of erdosproblems.com/1003 (page last edited 19 April 2026) and the statement `erdos_1003` of
  formal-conjectures (commit 8f228f2), quoted in Section 1, with the counting bound of Erdős, Pomerance and Sárközy
  (cited, not read; as recorded on that page).
* Erdős Problem a Day, "Erdős problem 1003 — wave7z report", dated 28 July 2026 (not refereed), Theorem 4: for every
  fixed `K` finitely many solutions with `max(ω(n), ω(n+1)) ≤ K`, and its "Consequently" sentence; by the report's
  own words "qualitative and ineffective" (remark after Corollary 4).
* T. Tao, forum comment of 30 October 2025 on erdosproblems.com/1003: the heuristic that solutions force more and more
  prime factors (remark after Corollary 4).
* K. Ford, arXiv:2002.12155v5: the construction of Graham, Holt and Pomerance (cited, not read; as stated in Ford's
  Lemma 1) from `j`, `j + k` with the same prime
  factors and "for odd k there are no such numbers j" (Section 1); `a φ(b) = b φ(a)` if and only if `a` and `b` have the
  same set of prime factors (p. 3, the paragraph after Theorem 3; remark after Lemma 5 of the note).
* P. Kinlaw, slides of 4 October 2015 on joint work with J. Bayless (slide 9): for a solution `n > 1`, `ω(n) ≥ 33` if
  `n ≡ 5 (mod 6)` and `ω(n + 1) ≥ 33` if `n ≡ 0 (mod 6)`; `ω(n) ≥ 27` if `n ≡ 1 (mod 6)` and `gcd(n, 35) = 1`, and
  `ω(n + 1) ≥ 27` if `n ≡ 4 (mod 6)` and `gcd(n + 1, 35) = 1` (Section 2).

### Reading of the source
* Corollaries 3 and 4 are in substance in Theorem 4 of the Erdős Problem a Day report and its "Consequently"
  sentence, since `max(ω(n), ω(n+1)) ≤ ω(n) + ω(n+1) ≤ 2 max(ω(n), ω(n+1))`; this comparison is ours (remark after
  Corollary 4).

### Argued in the note
* The construction of Graham, Holt and Pomerance gives nothing for the shift `k = 1` of Problem 1003, since by Ford's
  sentence no `j` exists for odd `k` (Section 1).

### Next question
* Is `ω n + ω (n + 1)` unbounded on the solutions of `φ n = φ (n + 1)`? By `erdos1003_iff_omegaUnbounded` this is
  equivalent to `erdos_1003` (the proposition `OmegaUnbounded`).
