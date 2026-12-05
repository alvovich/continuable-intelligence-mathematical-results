# Representation functions with prescribed rates: a limit of the range

This Lean project accompanies the note "Representation functions with prescribed rates: a limit
of the range" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `PrescribedRates.lean`; the definitions and the statement are in
`PrescribedRates/Statement.lean`.

## Formal scope

`rep A b n`: the number of vectors `k : Fin h → ℕ` with all `k i ∈ A` and `∑ i, b i * k i = n`,
for `A : Set ℕ` (so `0` may lie in `A`). `SameOrder g f`: `c f(x) ≤ g(x) ≤ C f(x)` for `x ≥ x₀`
with `c, C > 0`. `Regular f`: `SameOrder` of `∫ t in 1..x, f t / t` and `f`. `InRange h f`:
`c (x log x)^(1/h) ≤ f x ≤ C x` for `x ≥ x₀`. `Prescribes A b f`: the counting function
`#{k ∈ A | 1 ≤ k ≤ x}` and `rep A b ⌊x⌋₊` are of the order of `f x` and `f x ^ h / x`.
`Statement`: for every `h ≥ 3` there is a continuous `f` with `InRange h f` and `Regular f` such that
`¬ Prescribes A b f` for all positive `b` and all `A`. No axioms beyond `propext`,
`Classical.choice` and `Quot.sound` are used.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `PrescribedRates.main`, `PrescribedRates.Statement`, `PrescribedRates.fOf_range`, `PrescribedRates.not_prescribes_fOf`, `PrescribedRates.fOf`, `PrescribedRates.betaOf`, `PrescribedRates.gammaOf`, `PrescribedRates.gammaOf_nonneg`, `PrescribedRates.inRange_fOf`, `PrescribedRates.slope_low_pos`, `PrescribedRates.slope_high_le`, `PrescribedRates.top_exponent`, `PrescribedRates.bottom_exponent`, `PrescribedRates.exp_pi_lt`, `PrescribedRates.fOf_top`, `PrescribedRates.fOf_bottom`, `PrescribedRates.unbounded_fOf` |
| `lem:pigeon` | `PrescribedRates.exists_rep_ge`, `PrescribedRates.lowPart`, `PrescribedRates.mem_lowPart`, `PrescribedRates.ncard_eq_card_lowPart`, `PrescribedRates.rep_set_finite`, `PrescribedRates.sum_update_zero` |
| `lem:necessary` | `PrescribedRates.not_prescribes_of_unbounded`, `PrescribedRates.exists_mem_Ioc` |
| `lem:example` | `PrescribedRates.profile`, `PrescribedRates.continuous_profile`, `PrescribedRates.hasDerivAt_profile`, `PrescribedRates.profile_slope`, `PrescribedRates.fex`, `PrescribedRates.fex_pos`, `PrescribedRates.continuous_fex`, `PrescribedRates.fex_of_one_le`, `PrescribedRates.fex_growth`, `PrescribedRates.regular_fex_bounds`, `PrescribedRates.regular_fex` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the hypotheses `h ≥ 3` and `0 < b i` are satisfiable | `PrescribedRates.main_witness`, `PrescribedRates.coefficients_witness` |
| Remark after Theorem 1, the envelope and its attainment | `PrescribedRates.fOf_envelope`, `PrescribedRates.fOf_top`, `PrescribedRates.fOf_bottom` |
| Remark after Theorem 1, the form over the integers | `PrescribedRates.main_integers`, `PrescribedRates.prescribes_of_integers`, `PrescribedRates.fOf_floor` |

## Outside the Lean project

### Cited from the literature
* The case `h = 2` of the extended range, settled in the source (remark after Theorem 1).
* The quotation of the source: Theorem 1.4 of Táfula and the problem after it (Section 1).

### Scope
* Whether the condition of `lem:necessary`, together with the extended range and condition (ii), suffices is the
  next question (remark after Theorem 1).
