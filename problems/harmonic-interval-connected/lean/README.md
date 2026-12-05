# harmonic-interval-connected

Lean project for the finiteness of tuples of intervals of positive integers whose union is an interval
and whose sum of reciprocals is a positive integer (Erdős Problem 288, the case of a connected union).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `HarmonicConnected.lean`; the definitions and the statements are in
`HarmonicConnected/Statement.lean`.

## Formal scope

`StatementTwo`: the set of `erdos_288` of formal-conjectures (pairs `I : Fin 2 → ℕ+ × ℕ+` with
`(I j).1 ≤ (I j).2` and `∑ j, ∑ n ∈ Set.Icc (I j).1 (I j).2, n⁻¹ = n` for some `n : ℕ+`) restricted to
pairs whose intervals intersect, is finite (part (b) of Theorem 1 of the note, the intersecting case of Erdős
Problem 288). `StatementConnected`: for every `k`, the set of `erdos_288.variants.k_intervals` restricted to
tuples whose union `⋃ j, Set.Icc (I j).1 (I j).2` is an interval `Set.Icc a b` of `ℕ+`, is finite (part (a);
the restriction to a connected union is ours). `Statement` is their conjunction; `main : Statement`.
`two_finite` derives `StatementTwo` from `connected_finite` at `k = 2`, so the two parts are one result.
Proof: Lemma S (`sieve`), a Bertrand prime (`exists_sieve_prime`, mathlib
`Nat.exists_prime_lt_and_le_two_mul`), the bound on the largest element (`connected_bound`, `ends_lt_bound`,
with the constant `bound k`), and inclusion in a finite set of tuples with bounded ends (`connected_finite`).
`length_lt` is the length bound for arbitrary tuples with an integral sum. Satisfiability witnesses:
`two_nonempty`, `connected_nonempty` (the pair `[1, 1], [1, 1]`). No axioms beyond `propext`,
`Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicConnected.main`, `HarmonicConnected.Statement`, `HarmonicConnected.StatementTwo`, `HarmonicConnected.StatementConnected`, `HarmonicConnected.connected_finite`, `HarmonicConnected.two_finite` |
| `lem:sieve` | `HarmonicConnected.sieve`, `HarmonicConnected.padicNorm_double_sum_eq_one`, `HarmonicConnected.padicNorm_one_div` |
| `lem:prime` | `HarmonicConnected.exists_sieve_prime` |
| `cor:lengths` | `HarmonicConnected.length_lt` |
| `lem:connected` | `HarmonicConnected.connected_bound` |
| `lem:ends` | `HarmonicConnected.ends_lt_bound`, `HarmonicConnected.bound`, `HarmonicConnected.sum_Icc_pnat`, `HarmonicConnected.toFinset_Icc_eq` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, remark: both sets are nonempty | `HarmonicConnected.two_nonempty`, `HarmonicConnected.connected_nonempty`, `HarmonicConnected.onesPair` |
| Section 3, remark: the explicit form of the length bound for a pair (`K = 2`) | `HarmonicConnected.length_lt` |
| Section 5: the length bound for the pairs of the next question | `HarmonicConnected.length_lt` |

### Cited from the literature
* The question in the words of Erdős and Graham (1980, p. 34), of erdosproblems.com/288, and the statements
  `erdos_288` and `erdos_288.variants.k_intervals` of formal-conjectures (commit f606af1), quoted in Section 1.
* T. Tao, forum comment of 2 February 2026: both lengths are o(N), and the configuration of a short interval
  far above the other one (remarks of Sections 3 and 5).
* R. Nayak, research note (May 2026), Theorem 3.2: proof of the intersecting case, with its four pairs inside
  `{1, 2}` up to swapping (remark of Section 4).
* N. Gupta, the lemma `prime_avoids_blocks` (cited, not read; as quoted at lefttosolve.com, in the agent notes of 28 November
  2026) (remark of Section 3).

### Argued in the note
* The comparison with the lemma `prime_avoids_blocks` of N. Gupta (remark of Section 3): for `c p < B < (c + 1) p`,
  `c = ⌊B / p⌋`, its hypothesis needs `M ≥ c + 1`, that is `K (c + 1) (c + 1)! < p`, while Lemma S needs `K c c! < p`;
  for `B = c p` the two hypotheses coincide.
* The comparison with Nayak's Theorem 3.2 (remark of Section 4): his list of the four intersecting pairs gives the
  finiteness of part (b) of Theorem 1 at once, so part (b) was proved there earlier and his theorem is stronger; the proof
  of the note is a different one.

### Reading of the source
* The reading of the statements of formal-conjectures (remark of Section 1): the tuples are ordered, and an interval
  may occur more than once.
* The remark of Section 3 on N. Gupta: his lemma `prime_avoids_blocks` (reduction of the `k`-interval variant of
  Problem 288, pull request #2237, merged 26 November 2026) is read only as quoted in the agent notes of 28 November 2026
  on lefttosolve.com; its conclusion is that of Lemma S, under the hypothesis `K M M! < p` with every right end at most
  `M p`.
* The record of the search of 27 November 2026 (remark of Section 4): part (a) of Theorem 1 for `k ≥ 3` was not found.
* The translation of Tao's configuration into the notation of `Q` (remark of Section 5): `d` small compared with `B`.

### Next question
* Two separated intervals: is the set of `(c, d, e, B)` with `1 ≤ c ≤ d`, `d + 1 < e ≤ B` and
  `∑_{m=c}^{d} 1/m + ∑_{m=e}^{B} 1/m ∈ ℕ` finite? Stated in Section 5 of the note.
