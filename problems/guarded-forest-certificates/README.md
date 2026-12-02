# Guarded forest certificates for limit-sure reachability

Fix a memory update and an action support for a finite partially observable Markov decision process. On the resulting effective graph assume a valid labelled forest exists. For a forest $`F`$, let $`n_F`$ count its labels and $`\alpha_F\gt 0`$ be its coefficient. At nonnegative integer action ranks $`r`$, its weight is $`\alpha_F\varepsilon^{n_F\cdot r}`$. The ratio of total bad-forest weight to total forest weight tends to zero exactly when some good forest $`G`$ satisfies

```math
(n_B-n_G)\cdot r\ge1\qquad\text{for every bad forest }B.
```

A cost gap of at least $`\Delta`$ above any fixed valid forest $`G`$ bounds this ratio by $`(\sum_B\alpha_B/\alpha_G)\varepsilon^\Delta`$ for $`0\lt \varepsilon\le1`$, with the sum over bad forests. The note also gives conditions for reusing a Farkas infeasibility certificate after the effective graph changes.

This fixed-support result develops the forest formulation in the small-memory reachability setting of Asadi, Chatterjee, Saona and Shafiee (UAI 2025), using labelled forests as in Brice et al. Lean checks the forest-ratio statements. The note uses the Markov-chain tree formula to identify the ratio with the blind chain’s failure probability and compares it to failure in the original controller.

## Proof and the two guards

1. Contract absorbing classes to good and bad roots. Every nonroot has a positive path to a root, so choosing an edge that decreases root distance constructs a valid forest. Expanding its edge weights over action labels gives a monomial with positive coefficient $`\alpha_F`$. The normalizing power for the action probabilities is the same in every forest and cancels from the ratio.
2. If bad forests exist, let $`b`$ be their least cost and $`d`$ the least cost of any forest. Factoring out the lowest powers from numerator and denominator shows that the ratio divided by $`\varepsilon^{b-d}`$ tends to a strictly positive constant. Thus the ratio vanishes exactly when a good forest beats every bad one by at least one integer cost unit. With no bad forests the numerator is zero. Any feasible nonnegative real rank vector can also be scaled and rounded up to integer ranks while preserving the unit gap.
3. For an infeasible branch, take a nontrivial nonnegative rational combination of its rows whose weighted sum is componentwise nonpositive. Feasible ranks would force the same combination of left sides to be strictly positive. With the root map fixed, keep the same selected good forest and verify that it still qualifies. Then check that every positive-multiplier row still comes from a valid bad forest with the same label counts. More generally, if the rows change, recompute them using valid witnesses and check that the weighted sum is still componentwise nonpositive. A three-state example shows how enabling an action can remove a bad root or admit a different good forest.

## Formal scope

Lean verifies the quotient criterion, finite-parameter bound and certificate transfer on the effective graph. The note invokes the harmonic tree formula for the probability interpretation and the published rank-witness theorem when ranging over action supports. Almost-sure absorption and coupling to the original controller are argued in the note. Searching across memory updates, supports and good-forest choices involves additional discrete decisions.

[Small-memory reachability](https://proceedings.mlr.press/v286/asadi25b.html) · [Labelled forest formulation](https://arxiv.org/html/2610.13569v1)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](guarded-forest-certificates.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Forest-ratio limit criterion in Lean](lean/GuardedReachability/Policy.lean#L139)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
