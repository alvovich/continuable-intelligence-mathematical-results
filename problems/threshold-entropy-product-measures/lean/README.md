# The Fourier entropy of threshold functions under product measures

This Lean project accompanies the note of the same title by SOTA PROJECT. The question is from
Y. Shmalo, arXiv:2610.16069v1, Section 9.2.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `ThresholdEntropy.lean`.

| Module | Content |
| --- | --- |
| `ThresholdEntropy.Statement` | the cube, product measures, coefficients, influence, variance, entropy, threshold functions, the statement |
| `ThresholdEntropy.Cube` | expectations, independence, resampling |
| `ThresholdEntropy.Fourier` | the kernel identity, Parseval, derivatives |
| `ThresholdEntropy.Reference` | the reference weights |
| `ThresholdEntropy.Entropy` | the entropy bound |
| `ThresholdEntropy.Sperner` | anticoncentration |
| `ThresholdEntropy.Rank` | threshold functions, the rank estimate |
| `ThresholdEntropy.Main` | the theorem |
| `ThresholdEntropy.Extras` | the constant; functions that are pivotal in every direction (unate) |
| `ThresholdEntropy.Sanity` | the definitions on simple objects |

## Formal scope

`ThresholdEntropy.main` proves `Statement`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ThresholdEntropy.main`, `ThresholdEntropy.hplus_le`, `ThresholdEntropy.entropyConst_le` |
| `thm:log` | `ThresholdEntropy.entropy_le_log` |
| `lem:kernel` | `ThresholdEntropy.sum_fourier_sq`, `ThresholdEntropy.phi_complete` |
| `lem:deriv` | `ThresholdEntropy.fourier_eq`, `ThresholdEntropy.fourier_deriv_eq_zero`, `ThresholdEntropy.sum_mem_two`, `ThresholdEntropy.sum_defect_le`, `ThresholdEntropy.parseval` |
| `lem:weights` | `ThresholdEntropy.sum_rawWeight_le`, `ThresholdEntropy.sum_refWeight_le` |
| `lem:hit` | `ThresholdEntropy.expect_rawWeight_ge`, `ThresholdEntropy.expect_resample` |
| `lem:markov` | `ThresholdEntropy.expect_exp_ge`, `ThresholdEntropy.expect_exp_total_le` |
| `lem:coef` | `ThresholdEntropy.abs_fourier_le` |
| `prop:entropy` | `ThresholdEntropy.entropy_le`, `ThresholdEntropy.set_bound`, `ThresholdEntropy.expect_minor_le`, `ThresholdEntropy.exists_minor` |
| `lem:antichain` | `ThresholdEntropy.pivotal_ltf`, `ThresholdEntropy.antichain_pivotal` |
| `lem:anti` | `ThresholdEntropy.sum_prod_le`, `ThresholdEntropy.sum_fair_le`, `ThresholdEntropy.choose_half_sq_le`, `ThresholdEntropy.expect_inv_trues`, `ThresholdEntropy.expect_inv_sqrt_trues` |
| `lem:noise` | `ThresholdEntropy.noise_le`, `ThresholdEntropy.sum_fairProb_ge` |
| `lem:param` | `ThresholdEntropy.sum_rankParam_le` |
| `prop:rank` | `ThresholdEntropy.rank_lemma`, `ThresholdEntropy.log_one_add_le`, `ThresholdEntropy.sum_mem_fourier` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1 | `ThresholdEntropy.mu`, `ThresholdEntropy.expect`, `ThresholdEntropy.sigma`, `ThresholdEntropy.phi`, `ThresholdEntropy.fourier`, `ThresholdEntropy.influence`, `ThresholdEntropy.variance`, `ThresholdEntropy.Hplus`, `ThresholdEntropy.ltf`, `ThresholdEntropy.deriv`, `ThresholdEntropy.Pivotal`, `ThresholdEntropy.c₀`, `ThresholdEntropy.sigma_sq`, `ThresholdEntropy.entropyConst` |
| Section 2, `J_i` for pivotal directions | `ThresholdEntropy.defect`, `ThresholdEntropy.Pivotal.expect_sq` |
| Section 3, weights | `ThresholdEntropy.bitWeight`, `ThresholdEntropy.bitProb_mul_bitWeight`, `ThresholdEntropy.total`, `ThresholdEntropy.rawWeight`, `ThresholdEntropy.refWeight`, `ThresholdEntropy.nonconst`, `ThresholdEntropy.minor`, `ThresholdEntropy.rankParam`, `ThresholdEntropy.phi_abs_mean` |
| Section 4 | `ThresholdEntropy.heavier`, `ThresholdEntropy.rankBelow`, `ThresholdEntropy.rankUpTo`, `ThresholdEntropy.rankUpTo_eq`, `ThresholdEntropy.orient`, `ThresholdEntropy.agree`, `ThresholdEntropy.score_of_pivotal`, `ThresholdEntropy.fairProb`, `ThresholdEntropy.damp` |

Not claimed in Lean:

* the remarks on the literature and on consequences for formulas;
* optimality of the constant.
