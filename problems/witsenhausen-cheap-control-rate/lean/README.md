# Witsenhausen's counterexample at cheap control: a lower bound on the second-order gap (upper side of its exponent)

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `WitsenhausenRate.lean`. The main theorem is `WitsenhausenRate.main`, of type
`WitsenhausenRate.Statement`; the definitions and the statement are in
`WitsenhausenRate/Statement.lean`.

## Formal scope

The question (Zhu, arXiv:2609.18992v2, Section 7 "Conclusion", item "Second-order cheap-control
asymptotics", and Remark 5.8) asks for the rate at which `σ² - J*(k)/k²` tends to `0` as
`k → 0`, and for the `k`-dependent level count. Formalised here is a part of it, the upper side of the rate
exponent.

`prior s` is `N(0, s²)` (`s` is the source's `σ`). `cost s k f g` is Witsenhausen's cost
`k² E[(f(X₀) - X₀)²] + E[(f(X₀) - g(f(X₀) + N))²]` with `(X₀, N) ~ N(0, s²) ⊗ N(0, 1)`, a lower
Lebesgue integral. `Jstar s k` is its infimum over measurable `f` and `g`, `Gstar s k` is
`s² - Jstar s k / k²`, and `theta3 s = 32 s² / (4 s² - 1)²`. `Statement` says:

1. for `s > 0`, `k > 0`: `Jstar s k` is finite and `Gstar s k ≥ s² k² / (1 + k²)` (the bound is known: Wu-Verdú 2011,
   eq. (64); the note remarks, outside Lean, that it also follows at once from Zhu, Proposition 3.16, eq. (3.19),
   at `τ = σ k²/(1 + k²)`);
2. for `s > 1/2` and `ε > 0`: `Gstar s k ≥ k ^ (theta3 s + ε)` for all sufficiently small `k > 0`.

Together: `limsup_{k → 0} ln Gstar(k) / ln k ≤ min (2, θ₃(s))` for `s > 1/2` and `≤ 2` for `s > 0`
(`WitsenhausenRate.exponent_min`, `WitsenhausenRate.exponent_two`); for `s > 1/2`, `θ₃(s) < 2` exactly when
`s > (1 + √2)/2` (`WitsenhausenRate.theta3_lt_two_iff`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `WitsenhausenRate.Statement`, `WitsenhausenRate.main`, `WitsenhausenRate.gaussian_clause`, `WitsenhausenRate.three_clause`, `WitsenhausenRate.exponent_two`, `WitsenhausenRate.exponent_min`, `WitsenhausenRate.ratio_le` |
| the crossover `θ₃(s) < 2 ⟺ s > (1 + √2)/2` (abstract) | `WitsenhausenRate.theta3_lt_two_iff`, `WitsenhausenRate.theta3_crossover` |
| `lem:linear` | `WitsenhausenRate.cost_linear`, `WitsenhausenRate.Jstar_le_cost`, `WitsenhausenRate.Gstar_ge_of_cost_le` |
| `lem:pointwise` | `WitsenhausenRate.threeF`, `WitsenhausenRate.threeG`, `WitsenhausenRate.transport_le`, `WitsenhausenRate.estimation_le` |
| `lem:tails` | `WitsenhausenRate.tail_ge`, `WitsenhausenRate.abs_tail_le`, `WitsenhausenRate.std_tail_ge_pdf` |
| `prop:three` | `WitsenhausenRate.cost_three_le`, `WitsenhausenRate.gap_three` |
| `lem:asymp` | `WitsenhausenRate.asymp_bound`, `WitsenhausenRate.eventually_nhdsGT_of_atTop`, `WitsenhausenRate.theta3_eq` |

| Item | Lean declarations |
| --- | --- |
| main theorem | `WitsenhausenRate.main` |
| clause 1, the linear pair `f = c x`, `g = 0` | `WitsenhausenRate.gaussian_clause`, `WitsenhausenRate.cost_linear` |
| clause 2 | `WitsenhausenRate.three_clause` |
| the three-level pair and its threshold estimator | `WitsenhausenRate.threeF`, `WitsenhausenRate.threeG`, `WitsenhausenRate.transport_le`, `WitsenhausenRate.estimation_le` |
| the cost bound of the three-level pair | `WitsenhausenRate.cost_three_le`, `WitsenhausenRate.gap_three` |
| Gaussian tails | `WitsenhausenRate.abs_tail_le`, `WitsenhausenRate.tail_ge`, `WitsenhausenRate.std_tail_ge_pdf`, `WitsenhausenRate.lintegral_sq_gaussian` |
| the two-scale comparison and `k = exp (-r²)` | `WitsenhausenRate.asymp_bound`, `WitsenhausenRate.eventually_nhdsGT_of_atTop` |
| the thresholds `A₁ = 16 s² / (4 s² - 1)` and `θ₃` | `WitsenhausenRate.theta3_eq`, `WitsenhausenRate.threshold_iff`, `WitsenhausenRate.theta3_le_of_threshold` |
| two-set lower bound on the error of any estimator | `WitsenhausenRate.mmse_ge_two_set` |
| overlap of two weighted unit Gaussians in closed form | `WitsenhausenRate.lintegral_min_weighted`, `WitsenhausenRate.weighted_le_of_ge`, `WitsenhausenRate.weighted_ge_of_le` |
| sanity checks | `WitsenhausenRate.main_witness`, `WitsenhausenRate.cost_null`, `WitsenhausenRate.Jstar_le_null`, `WitsenhausenRate.Gstar_le_sq`, `WitsenhausenRate.Gstar_pos`, `WitsenhausenRate.theta3_crossover` |

Not claimed in Lean:

* the lower side of the exponent (an upper bound `Gstar s k ≤ k ^ (θ(s) - ε)`), hence the value of
  the rate itself;
* the level count of minimizers, and any statement about minimizers;
* the variational form `inf_Q {k² W₂²(P, Q) + mmse(Q)}` of the source (its value equals `Jstar` by
  the source's Theorem 1.7, not checked in Lean);
* `mmse_ge_two_set` and `lintegral_min_weighted` are bricks for the lower side and are not used by
  `main`.
