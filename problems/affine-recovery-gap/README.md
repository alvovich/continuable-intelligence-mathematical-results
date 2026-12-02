# The affine gap for recovery from coupled point samples

How much worst-case error does an affine decoder incur when the unknown components obey a common sum constraint? In *Optimal prediction of vector-valued functions from point samples* (Journal of Complexity, 2026, §5), Simon Foucart asks whether the ratio between optimal affine and unrestricted risks admits a dimension-independent bound. [Source paper](https://foucart.github.io/publi/OR_Multivalued_v_final.pdf).

For every $`d\ge 1`$, the construction gives compact convex component models on a finite sample space with $`N=2d`$ components. Their sum is prescribed at every point. All components are observed at the same sample points, and the target is their vector of values at a further point, with $`\ell_1`$ loss. The minimax risks satisfy

```math
\frac{R_{\mathrm{aff}}}{R_*}\ge \sqrt{\frac{N}{24}}.
```

A second realization has nonnegative components summing to one and the same risk ratio. The lower bound grows with dimension in both models and answers Foucart’s question.

## Proof outline

1. Let $`S=\{-1,1\}^d`$ and take bounded functions $`z:S\to[-1,1]`$ as the hidden states. The map $`H`$ extracts their first-order Walsh coefficients. The observation $`Qz`$ deletes precisely this linear component. If an affine estimator has linear part $`A`$, its residual $`H-AQ`$ must recover every embedded linear function. Testing on pairs $`z,-z`$ cancels the estimator’s constant term. Averaging suitable sign tests gives the lower bound $`c_d=\mathbb E|\sum_{j=1}^d s_j|`$ for independent uniform signs $`s_j`$. The zero estimator attains $`c_d`$.
2. Two states with the same observation can have targets two units apart. At the same time, every observation fiber has target diameter at most two in $`\ell_1`$. Choosing any feasible representative in each fiber proves $`1\le R_*\le2`$. The second and fourth moments of $`\sum_j s_j`$ are $`d`$ and $`3d^2-2d`$. Cauchy–Schwarz then yields $`c_d\ge\sqrt{d/3}`$.
3. To realize the cube experiment by actual point samples, embed $`x\in\mathbb R^d`$ in the component pairs $`(x_j/2,-x_j/2)`$. This preserves the $`\ell_1`$ norm and its pairwise-difference inverse is contractive. Additional unsampled marker values enforce the common state across components. Translating and rescaling all components makes them probability vectors while multiplying both optimal risks by the same positive factor.

## Formal scope

Lean checks the sample construction, the transfer in both decoder classes, the exact affine optimum and both ratio bounds. The choice of one feasible representative per fiber is an existence proof for unrestricted recovery. Foucart’s Proposition 13 supplies the matching upper order $`O(\sqrt N)`$ in the literature. The package proves the lower order within the coupled observation model.

[Minimax risk-ratio bound in Lean](lean/CoupledAffineRecovery/Risk.lean#L149) · [Preservation of the ratio in the probability model](lean/CoupledAffineRecovery/SimplexRisk.lean#L138)

[Guide](GUIDE.pdf) · [Research note](affine-recovery-gap.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
