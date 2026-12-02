# Reachable predecessors for progress consistency

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In the
directory containing `lakefile.toml`, run

```sh
lake build
```

First-time setup requires network access for the Lean 4.33.1 toolchain and the
dependencies pinned in `lake-manifest.json`. The Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`. Running
`lake exe cache get` before the build can speed it up by downloading available
precompiled Mathlib files. The entry point is `ProgressFibers.lean`; it imports
`ProgressFibers/Basic.lean`, `ProgressFibers/GlobalExample.lean`,
`ProgressFibers/QueryCount.lean`, `ProgressFibers/GraphSearch.lean` and
`ProgressFibers/Quotient.lean`.

| Note | Lean declarations in ProgressFibers |
| --- | --- |
| Infinite-word residuals and progress consistency | winning, winning_prepend_iff, winning_mono_eval, ProgressConsistent |
| Lemma 1 | progressConsistent_iff_no_badPair |
| Theorem 2 | progressConsistent_iff_reachable_predecessor_test, progressConsistent_iff_predecessor_test |
| Theorem 2, total lower fibers and total order | exists_predecessor_of_total_lower_fiber, progressConsistent_iff_total_lower_fiber_test, progressConsistent_iff_total_order_test |
| §2, query counts: `max(0, k-1)` queries against `k(k-1)/2` pairs of Lemma 1 in a fiber | StrictTotalOn.card_filter_has_lower, StrictTotalOn.card_filter_pairs, card_predecessorQueries, card_predecessorQueries_int, card_fiberLassoPairs, card_fiberLassoPairs_eq |
| §2, fibers as reachability in `M × Q` | reflTransGen_edge_iff, reachable_iff_product, mem_fiberSet_iff |
| §2, search in `M × Q × Q` from `(s, b_s(q), q)` to `(s, q, q)` | search_iff |
| §2, successful search and prefix give an explicit losing lasso | lasso_not_winning, search_gives_losing_lasso, search_not_progressConsistent |
| §2, one reverse search from `(s, q, q)` batches the queries | reverse_search_batches, mem_searchSet_iff |
| §2, reachability as a fixed point within `card` rounds; computed tests | exists_stationary, mem_closure_iff, predecessorTest_iff, batchedLassoTest_iff |
| Example 3, monotone transitions, nested languages, strictness with `c^ω`, `b^ω`, `a^ω` | GlobalExample.objStep_monotone, GlobalExample.winning_nested, GlobalExample.strict_q0_q1, GlobalExample.strict_q1_q2, GlobalExample.strict_q2_q3, GlobalExample.improves_q0_q1, GlobalExample.improves_q1_q2, GlobalExample.improves_q2_q3, GlobalExample.residualSeparated |
| Example 3, reachable nonaccepting pairs `(s,0)`, `(t,1)`, `(s,2)` reached by `ε`, `b`, `a` | GlobalExample.invariant_step, GlobalExample.reachable_nonaccepting_iff, GlobalExample.reachable_s_q0, GlobalExample.reachable_t_q1, GlobalExample.reachable_s_q2 |
| Example 3, global adjacent pairs give no lasso | GlobalExample.not_same_fiber_q0_q1, GlobalExample.not_same_fiber_q1_q2, GlobalExample.no_badPair_q0_q1, GlobalExample.no_badPair_q1_q2, GlobalExample.q3_accepting, GlobalExample.no_badPair_q2_q3, GlobalExample.globalAdjacent_test_passes |
| Example 3, `a` witnesses (1) for `(s,0,2)`; the test detects it with `b_s(2) = 0` | GlobalExample.badPair_s_q0_q2, GlobalExample.not_progressConsistent, GlobalExample.reachablePredecessor_s_q0_q2, GlobalExample.predecessor_test_detects |
| Proposition 4 | goodPrefix_absorbing, winning_goodPrefix, goodPrefix_finite_order_iff |
| §3, universality by a reachable cycle outside the accepting set | winning_eq_univ_iff_no_cycle |
| §3, quotient by finite right languages: congruence, acceptance, objective, separation | rightSetoid_iff, rightSetoid_step, rightSetoid_accept, quotientDFA, winning_quotient, winning_quotient_start, quotient_absorbing, cls_eq_iff, quotient_residualSeparated |
| §1 and §3, reduction to separated residuals | progressConsistent_quotient_iff, progressConsistent_iff_no_badPair_quotient |
| Example 5 | NormalizationExample.raw_finite_strict, NormalizationExample.raw_semantic_eq, NormalizationExample.false_raw_witness, NormalizationExample.raw_progressConsistent |
| Example 5, winning streams contain `a`; universal `r` and `f`; normalization identifies `p` and `q` | NormalizationExample.winning_raw_p, NormalizationExample.winning_raw_q, NormalizationExample.winning_raw_r, NormalizationExample.winning_raw_final, NormalizationExample.improves_target_universal, NormalizationExample.goodPrefix_r_accepting, NormalizationExample.goodPrefix_rightLanguage_p_q, NormalizationExample.quotient_identifies_p_q |

The formal theorem is about streams, finite words, DFAs and chromatic
memory tables. In Example 5 the letter `a` is `true` and `b` is `false`. The
query counts assume totality of residual inclusion within the fiber, which
total residual inclusion implies; `k - 1` is truncated subtraction, and
`card_predecessorQueries_int` states it as `max(0, k - 1)`. The computed tests
`predecessorTest` and `batchedLassoTest` take a Boolean procedure `le` together
with the hypothesis that `le p q = true` exactly when the winning language of
`p` is contained in that of `q`; this is the supplied table of the note.

## Outside the Lean project

### Reading of the source

- The order by inclusion of winning languages is the continuation-language order of Bouyer, Fijalkow, Randour and Vandenhove [1, Section 2] (§1).
- Progress consistency is Definition 11 of Bouyer, Fijalkow, Randour and Vandenhove [1], and Lemma 1 is their Lemma 25 (§1).
- Marking the universal states is the standard good-prefix construction of Kupferman, Lustig and Vardi [2, proof of Theorem 10] (§3, paragraph after Proposition 4).
- The SAT implementation accompanying the paper of Bouyer, Fijalkow, Randour and Vandenhove [1] uses all comparable pairs (§2, paragraph after Theorem 2).

### Scope

- Distinct states are first assumed to have distinct winning languages (§1); the rows for the reduction to separated residuals remove the assumption.
- The counts describe the fixed-table test, and the reduction applies to verification of a supplied table (§2, paragraph after Theorem 2).
- The next question is the synthesis complexity question of Bouyer, Fijalkow, Randour and Vandenhove [1, §6.2] (§2, paragraph after Theorem 2).
