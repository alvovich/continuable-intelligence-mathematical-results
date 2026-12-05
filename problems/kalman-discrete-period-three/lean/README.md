# A period-three orbit at the slope 73/34 for a discrete-time Lur'e system

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `KalmanPeriodThree.lean`. The main theorem is `KalmanPeriodThree.main`, of type
`KalmanPeriodThree.Statement`; the definitions and the statement are in
`KalmanPeriodThree/Statement.lean`.

## Formal scope

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` of arXiv:2607.23599, Example 2, read as
its difference equation with zero initial conditions on signals indexed by `ℕ` (`G1Out`). The
nonlinearities are the functions `φ : ℝ → ℝ` with `φ(0) = 0` and difference quotients in `[0, κ]`
(`SlopeRestricted κ φ`). The loop is `e₂ = G₁ e₁ + u₂`, `e₁ = u₁ + φ(e₂)` (positive feedback,
`Loop`). `RobustlyStable κ` says: for every such `φ` the loop has exactly one solution for every
input pair, and `‖P_N e‖₂ ≤ γ ‖P_N u‖₂ + β` for all solutions and all `N`, with constants depending
on `φ`. `kappaAbs` is the supremum of the `κ > 0` with `RobustlyStable κ`. `HasPeriodThree κ` says
that the autonomous loop has a nonzero solution with period dividing `3` for some such `φ`.
`Statement` says:

1. For every real `κ ≥ 73/34` the function `φ*(x) = (73/34) min(max(x - 2166, 0), 3774)` is
   slope-restricted in `[0, κ]`, its loop is well-posed and not bounded, the autonomous loop has the
   `3`-periodic solution `x = (2166, -4383, 5940)`, `y = (0, 0, 8103)`, and the input
   `(-2970, 1674, 0, 0, …)` has a response that is `3`-periodic from time `2` on, nonzero and of
   unbounded energy.
2. `RobustlyStable κ` implies `κ < 73/34`, and `kappaAbs ≤ 73/34`.
3. For every real `κ`: `HasPeriodThree κ` holds exactly when `κ ≥ 73/34`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `KalmanPeriodThree.Statement`, `KalmanPeriodThree.main`, `KalmanPeriodThree.robustlyStable_lt`, `KalmanPeriodThree.kappaAbs_le`, `KalmanPeriodThree.hasPeriodThree_iff`, `KalmanPeriodThree.phiStar`, `KalmanPeriodThree.slopeRestricted_phiStar`, `KalmanPeriodThree.orbitX`, `KalmanPeriodThree.orbitY`, `KalmanPeriodThree.orbit_periodic`, `KalmanPeriodThree.orbit_phi`, `KalmanPeriodThree.inputStar`, `KalmanPeriodThree.resp_loop`, `KalmanPeriodThree.resp_periodic`, `KalmanPeriodThree.resp_unbounded`, `KalmanPeriodThree.not_bounded_phiStar`, `KalmanPeriodThree.g1Out_state` |
| `lem:wellposed` | `KalmanPeriodThree.wellPosed`, `KalmanPeriodThree.loop_forward`, `KalmanPeriodThree.loop_unique` |
| `lem:threshold` | `KalmanPeriodThree.period_three_threshold`, `KalmanPeriodThree.cone_zero`, `KalmanPeriodThree.G1Periodic.diff₀₁`, `KalmanPeriodThree.G1Periodic.diff₁₂`, `KalmanPeriodThree.G1Periodic.diff₂₀`, `KalmanPeriodThree.G1Periodic.x₀`, `KalmanPeriodThree.SlopeRestricted.sq_le` |
| `prop:small` | `KalmanPeriodThree.robustlyStable_small`, `KalmanPeriodThree.kappaAbs_ge`, `KalmanPeriodThree.g1_energy_le`, `KalmanPeriodThree.dissipation`, `KalmanPeriodThree.storage` |

Checks of the definitions:

| Note | Lean declarations |
| --- | --- |
| the impulse response and the companion realization of `G₁` | `KalmanPeriodThree.g1Out_impulse`, `KalmanPeriodThree.g1Out_state` |
| members of the class, empty class for `κ < 0` | `KalmanPeriodThree.slopeRestricted_zero`, `KalmanPeriodThree.slopeRestricted_linear`, `KalmanPeriodThree.not_slopeRestricted_neg` |
| the periodic equation determines `x` | `KalmanPeriodThree.g1Periodic_zero` |
| `RobustlyStable` is not empty: it holds for `κ = 1/60`, so `1/60 ≤ kappaAbs`; models of the hypotheses | `KalmanPeriodThree.robustlyStable_small`, `KalmanPeriodThree.statement_witness`, `KalmanPeriodThree.kappaAbs_ge`, `KalmanPeriodThree.bounded_small` |
| the `ℓ₂` gain of `G₁` is at most `30` (storage function with an exact `LDLᵀ` certificate) | `KalmanPeriodThree.g1_energy_le`, `KalmanPeriodThree.dissipation`, `KalmanPeriodThree.storage` |

## Outside the Lean project

### Cited from the literature
* The counterexamples of order two to the discrete-time Kalman conjecture of Heath, Carrasco and de la Sen (cited, not read;
  after its abstract and Seiler and Carrasco), in the remark after Proposition 2.
* Proposition 1 of Seiler and Carrasco (arXiv:2009.02468), in the remark after Proposition 2.
* The bound `κ > 2.15` and the Nyquist value `2.17` reported by Kharitenko and Scherer, Theorem 2 of Claasen et al. (cited, not
  read; as quoted by Kharitenko and Scherer), and the numerical tests of Kharitenko giving robust stability up to `2.1466`, in
  the remark after Proposition 2.

### Reading of the source
* That the problem asks for a sharp low-dimensional discrete-time Lur'e counterexample to Kalman's conjecture, and that the
  necessity in Theorem 1(3) is of the type of Theorem 2 of Claasen et al., in the remark after Proposition 2.
* That in arXiv:2607.23599 the gain is uniform over the class (as stated in arXiv:2210.14992), in Section 1.

### Scope
* Robust stability for `κ < 73/34` (the matching lower bound), with the gain uniform over the class as in arXiv:2607.23599, is
  the next question.

### Argued in the note
* That Proposition 1 of Seiler and Carrasco, applied to the plant `G_1` of Kharitenko at the frequency `2π/3`, gives the number
  `73/34` and a destabilizing nonlinearity of period three for `κ ≥ 73/34` (remark after Proposition 2; not checked in Lean,
  where Theorem 1 is proved directly).
* That robust stability with the gain uniform over the class, as in arXiv:2607.23599, implies `RobustlyStable κ`, so that
  Theorem 1(2) holds for that notion as well (Section 1, the sentence before Theorem 1, with Lemma 3).
