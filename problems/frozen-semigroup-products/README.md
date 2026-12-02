# Nonconvergence of frozen semigroup products

Dahya asked whether semigroup products frozen at partition endpoints converge in the compact-open strong topology along a self-similar partition system (arXiv:2501.16314, Section 7.3). The note constructs a compact-open strongly continuous family of commuting contraction $`C_0`$-semigroups of positive multiplication operators on $`L^2(\mathbb R/\mathbb Z)`$.

For either choice of endpoint and along every cofinal system of finite partitions, the frozen product converges to zero **in operator norm** at each fixed $`s\lt t`$. On the diagonal it is always the identity. The resulting discontinuity precludes compact-open strong convergence, which would give uniform convergence on compact time sets for each vector. Every self-similar system in the question is cofinal. Lean checks the counterexample on real $`L^2`$, and the note gives its complex counterpart.

## How the pointwise limit becomes discontinuous

1. On the circle, place continuous periodic bumps with summable support lengths. Their heights and frequencies are chosen so that every time interval $`[s,t]`$ of positive length contains a full plateau of each sufficiently high frequency after any spatial translation. Each such plateau contributes at least one to the integral. Borel–Cantelli makes the sum $`a`$ finite almost everywhere, while the integrals of its finite continuous partial sums over translated intervals grow without bound, uniformly in the translation.
2. Define $`T_\tau(h)f(x)=e^{-ha(x-\tau)}f(x)`$ for $`h\ge0`$. Multiplication gives commutation and contractivity. Dominated convergence gives strong continuity in $`h`$, and translation conjugacy gives the required compact-open strong continuity in $`\tau`$.
3. The frozen product multiplies by the exponential of the negative tagged sum of $`a`$. Given $`M\gt 0`$ and $`s\lt t`$, first choose a finite continuous partial sum whose integral is large for every spatial shift. Its uniform continuity then gives one mesh threshold for which either endpoint sum is at least $`M`$ almost everywhere. The operator norm is therefore at most $`e^{-M}`$. Cofinality enforces this mesh threshold.
4. At $`s=t`$, every time increment vanishes, and every product is the identity. A compact-open strong limit would send each vector to a continuous function of the two times. Taking a nonzero vector contradicts the jump from that vector on the diagonal to zero immediately off it.

## Formal scope

The real-space Lean construction covers the measure estimate, the partial sums, continuity, cofinality of self-similar systems and both endpoint rules. The complex-space argument uses the same positive multipliers and bounds in the note. Thus the failure concerns uniform strong convergence on compact time sets even though at each individual pair of times the operators have a norm limit.

[Source question](https://arxiv.org/abs/2501.16314v6)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](frozen-semigroup-products.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Nonconvergence on self-similar systems in Lean](lean/FrozenSemigroupProducts/Products.lean#L329)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
