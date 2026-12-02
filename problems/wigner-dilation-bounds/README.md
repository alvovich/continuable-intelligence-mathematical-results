# Commuting dilation bounds for Gaussian random matrix tuples

Gerhold, Scherer and Shalit discuss a proposed limit of one for the commuting dilation constants of half-scaled Wigner tuples and a corresponding containment for the semicircular matrix range. This note examines the Gaussian ensemble at each fixed number of coordinates. [Source paper, Remark 2.8](https://arxiv.org/abs/2510.12540v2)

## Result

Fix $`d\ge1`$. At each size $`N`$, take $`d`$ independent GUE matrices $`X_i^{(N)}`$ normalized by $`\mathbb E\,\mathrm{tr}((X_i^{(N)})^2)/N=1`$. Let $`c_N`$ be the least scale for which the tuple $`X^{(N)}/2`$ is a simultaneous compression of scaled commuting self-adjoint unitaries. With arbitrary coupling between sizes, almost surely

```math
\frac{\sqrt d}{4}\le\liminf_{N\to\infty}c_N
\le\limsup_{N\to\infty}c_N\le\frac{1+\sqrt d}{2}.
```

The half-scaled free semicircular tuple has commuting dilation constant exactly one. For every fixed $`d\ge17`$ the lower bound rules out the proposed convergence to one. We also quantify the resulting separation when comparing matrix ranges across all matrix levels. At every fixed matrix level, the ranges converge in Hausdorff distance.

## From finite matrices to the limit

- **Test a candidate dilation by its sign effects.** A scale $`r`$ for $`X/2`$ gives positive operators $`E_\varepsilon`$ indexed by sign vectors, summing to the identity with first moments $`X_i/(2r)`$. Let $`M(X)=\max_\varepsilon\|\sum_i\varepsilon_i X_i\|`$ and $`\tau_N=\mathrm{tr}/N`$. Taking the trace of the signed sums against these effects gives $`c(X/2)\ge\sum_i\tau_N(X_i^2)/(2M(X))`$ for a nonzero tuple. In the other direction, explicit quadratic effects built from $`I+\sum_i\varepsilon_i Z_i`$ and the positive remainder $`I-\sum_i Z_i^2`$ give $`c(X/2)\le \|\sum_iX_i^2\|^{1/2}/2`$.
- **Pass to Gaussian limits.** The normalized sum of traces tends to $`d`$, the largest signed norm tends to $`2\sqrt d`$, and the square root of the square-sum norm tends to $`1+\sqrt d`$. For each trace the variance is $`2/N^2`$, so summable tail bounds yield almost-sure convergence without independence between sizes. Substitution into the finite inequalities gives the interval above.
- **Identify the limiting dilation constant.** On full Fock space, the creation operators and the vacuum projection give a positive sign family whose first moments are the half-scaled semicircular variables. This realizes scale one. The norm of any single coordinate gives the reverse inequality. The scalar matrix range already omits the all-ones cube vertex when $`d\gt 1`$.

The written proof cites strong convergence of Gaussian matrix polynomials and the known fixed-level theorem of Gerhold and Shalit. The formal development starts from independent standard real Gaussian coordinates at each size. It proves the scalar limits and the Hermitian matrix-pencil estimates used to obtain fixed-level convergence. The separation at $`d\ge17`$ concerns the supremum over all matrix levels, which can detect behavior at the growing level $`N`$. [Gerhold and Shalit on matrix ranges](https://arxiv.org/abs/1911.12102)

## Formal verification

Lean verifies the semicircular value, almost-sure interval and fixed-level convergence in the compression formulation. Gerhold, Scherer and Shalit identify that formulation with their dilation constant in the cited remark.

[Almost-sure bounds for the Gaussian dilation constants](lean/WignerDilation/OperatorProofs/GUEExactInterval.lean#L20) · [Convergence at fixed matrix levels](lean/WignerDilation/OperatorProofs/GUEApplications.lean#L36)

[Guide](GUIDE.pdf) · [Research note](wigner-dilation-bounds.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `WignerDilation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
