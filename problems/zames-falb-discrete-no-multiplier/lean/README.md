# No O'Shea-Zames-Falb multiplier for the plant G1 at slope bound 2

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ZamesFalbDiscrete.lean`. The main theorem is `ZamesFalbDiscrete.main`, of type
`ZamesFalbDiscrete.Statement`; the definitions and the statement are in
`ZamesFalbDiscrete/Statement.lean`.

## Formal scope

`ZamesFalbDiscrete.main` proves `Statement`: there is no real sequence `m : ℤ → ℝ` with `m_j ≤ 0` for
`j ≠ 0`, `∑_j m_j` convergent and `∑_j m_j ≥ 0` (a doubly hyperdominant Toeplitz multiplier,
arXiv:2210.14992v1, Section 2.4) such that `Re {M(e^{iω}) (G1(e^{iω}) - 1/2)} < 0` for every `ω ∈ [0, 2π]`,
where `M(e^{iω}) = ∑_j m_j e^{-iωj}` and `G1(z) = (1.1 z + 0.6)/(z^2 + 1.8 z + 0.9)` (arXiv:2210.14992v1,
Section 4; arXiv:2607.23599v1, Example 2). The note takes this condition as the O'Shea-Zames-Falb test for
nonlinearities with slope in `[0, 2]`: the frequency condition of Conjecture 1 of arXiv:2112.07456v1 for the plant
after the loop transform `G ↦ G - 1/κ` (arXiv:2607.23599v1, Section 2.2).

The authors of arXiv:2210.14992v1 (Section 4) state without proof, on the evidence of a
linear program with `N = 5`, that no multiplier exists for `κ > 1.86`; `Statement` proves the case `κ = 2`
(plant `G1 - 1/2` after the loop transform), for linear time-invariant multipliers only. Conjecture 1 of
arXiv:2112.07456v1, whose necessity direction that paper calls the Carrasco conjecture (Section 3), is not answered
here. Section 1 there says that the Carrasco conjecture "would thus be disproved if one could find an LTI system
that cannot be characterised by any OZF multiplier but can be characterised by a nonlinear multiplier we
proposed"; the note reads the second half as robust stability of the same loop, which is not part of `Statement`. The zero-excess class of arXiv:2112.07456v1, Definition 4,
is not used: a sequence with `∑_j m_j = 0` fails the strict inequality for every plant (its transfer function at `ω = 0` is `0`; `ZamesFalbDiscrete.zeroExcess_fails`).

The certificate (weights `21/25`, `4/25` at `2π/5`, `4π/5`) was found by a floating-point maximisation over
the weights and rationalised; the closed forms were computed in rational arithmetic. The Lean kernel checks
every identity and inequality; the computations are not part of the proof.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ZamesFalbDiscrete.main` |
| `cor:margin` | `ZamesFalbDiscrete.no_margin_multiplier` |
| `prop:sanity` | `ZamesFalbDiscrete.zeroExcess_fails`, `ZamesFalbDiscrete.multiplierResponse_at_zero`, `ZamesFalbDiscrete.ozfTest_zero`, `ZamesFalbDiscrete.ozfTest_G1_small`, `ZamesFalbDiscrete.isOZFMultiplier_identity`, `ZamesFalbDiscrete.multiplierResponse_identity`, `ZamesFalbDiscrete.zero_multiplier`, `ZamesFalbDiscrete.normSq_denom`, `ZamesFalbDiscrete.denom_ne_zero`, `ZamesFalbDiscrete.isOZFMultiplier_of_normalized` |
| `lem:duality` | `ZamesFalbDiscrete.not_ozfTest_of_certificate`, `ZamesFalbDiscrete.hasSum_weighted_ozf`, `ZamesFalbDiscrete.shifted`, `ZamesFalbFrequencies.weighted`, `ZamesFalbFrequencies.hasSum_multiplier` |
| `lem:values` | `ZamesFalbDiscrete.cos_angle`, `ZamesFalbDiscrete.sin_angle_sq`, `ZamesFalbDiscrete.G1_angle`, `ZamesFalbDiscrete.G1_two_angle`, `ZamesFalbDiscrete.P1`, `ZamesFalbDiscrete.Q1`, `ZamesFalbDiscrete.P2`, `ZamesFalbDiscrete.Q2`, `ZamesFalbDiscrete.div_mk` |
| `lem:periodic` | `ZamesFalbDiscrete.trig_emod`, `ZamesFalbDiscrete.trig_zero`, `ZamesFalbDiscrete.trig_one`, `ZamesFalbDiscrete.trig_two`, `ZamesFalbDiscrete.trig_three`, `ZamesFalbDiscrete.trig_four` |
| `lem:cert` | `ZamesFalbDiscrete.freqs`, `ZamesFalbDiscrete.weights`, `ZamesFalbDiscrete.weighted_eq`, `ZamesFalbDiscrete.weighted_zero`, `ZamesFalbDiscrete.weighted_emod`, `ZamesFalbDiscrete.weighted_zero_closed`, `ZamesFalbDiscrete.weighted_zero_pos`, `ZamesFalbDiscrete.gap_one`, `ZamesFalbDiscrete.gap_two`, `ZamesFalbDiscrete.gap_three`, `ZamesFalbDiscrete.gap_four`, `ZamesFalbDiscrete.gaps_pos`, `ZamesFalbDiscrete.cert_zero`, `ZamesFalbDiscrete.cert_le`, `ZamesFalbDiscrete.sqrt5_lo`, `ZamesFalbDiscrete.sqrt5_hi` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| plant, multiplier class, transfer function, test | `ZamesFalbDiscrete.G1`, `ZamesFalbDiscrete.IsOZFMultiplier`, `ZamesFalbDiscrete.multiplierResponse`, `ZamesFalbDiscrete.OZFTest`, `ZamesFalbDiscrete.Statement` |
| satisfiability of the negated predicate | `ZamesFalbDiscrete.statement_witness` |

`ZamesFalbDiscrete/Frequencies.lean` and `ZamesFalbDiscrete/Sound.lean` (namespace `ZamesFalbFrequencies`) are
copies from our note on two frequencies that exclude a Zames-Falb multiplier; the proof of
`ZamesFalbDiscrete.not_ozfTest_of_certificate` adapts its `not_hasSuitable`.

## Outside the Lean project

### Cited from the literature
* Conjecture 1 and the name Carrasco conjecture for its necessity direction (Section 3), Definition 4 and the route
  to a disproof in Section 1: Su, Seiler, Carrasco, Khong,
  arXiv:2112.07456v1 (Automatica 150 (2023), 110872).
* The class of doubly hyperdominant Toeplitz multipliers (Section 2.4), the plant and the numerical claim that no
  multiplier exists for `κ > 1.86` (`N = 5`, Section 4), the exactness question (Section 6) and the frequency
  certificate of Theorem 11 (Proposition 1 of Zhang, Carrasco and Heath, arXiv:2008.11975) with the
  unbiasedness condition (Section 5.2): Kharitenko and Scherer, arXiv:2210.14992v1 (IEEE TAC 69 (2024)).
* The frequency certificate with arbitrary frequencies (Theorem 4, p. 5), its specialisation Proposition 1, and the
  class `M_odd` of multipliers for odd nonlinearities (Definition 4, p. 3): Zhang, Carrasco and Heath,
  arXiv:2008.11975v2 (IEEE TAC, doi:10.1109/TAC.2021.3095418).
* The loop transform `G ↦ G - 1/κ` (Section 2.2), the bound `1.8408` attributed to Kharitenko-Scherer, and
  the claimed robust stability of `G1` against slope-restricted nonlinearities in `[0, 2]` with rational
  certificates (Example 2, Appendix A), stated there to disprove Carrasco's conjecture: Kharitenko,
  arXiv:2607.23599v1.
