# Location of a Chebyshev center for an oblique projection

Foucart and Liao ask when a local Chebyshev center belongs to the subspace determined by the model and observations (*S-procedure relaxation: a case of exactness involving Chebyshev centers*, 2024, §5). The note treats an oblique model projection with the source’s prior on the norm of the projected vector. [Source paper](https://doi.org/10.1007/978-3-031-66497-7_1).

On $`\mathbb R^3`$, set $`P(x,z,w)=(x,z,x-z)`$ and $`\Lambda(x,z,w)=(x,w)`$. For data $`y\in\mathbb R^2`$, the feasible set consists of $`f`$ satisfying $`\lVert Pf\rVert\le1`$ and $`\lVert\Lambda f-y\rVert\le1`$. For every $`\lVert y-(7/4,0)\rVert\le1/100`$, this set has a Chebyshev center and every such center lies outside $`\ker P+\mathop{\mathrm{ran}}\nolimits\Lambda^*`$, the plane $`z=0`$.

Indeed, translating any candidate center in that plane by $`e_2/16`$ decreases its squared worst-case error by more than $`1/256`$. Thus the counterexample persists throughout a neighborhood of the datum.

## Proof outline

1. Direct calculation gives $`P^2=P`$, $`P^*\ne P`$, and $`\Lambda\Lambda^*=I_2`$. At $`f_0=(4/5,2/5,0)`$ the squared prior norm is $`24/25`$ and the residual for the reference datum is $`19/20`$. This same point is strictly feasible throughout the data disc. The prior bounds $`x,z`$, the observations bound $`w`$, and the resulting closed, bounded feasible set is compact. Its continuous worst-distance function is coercive and attains a minimum.
2. Every feasible point has $`x\ge37/50`$ by the observation bound. If $`z\le1/16`$, then $`x^2+z^2+(x-z)^2\ge(37/50)^2+(37/50-1/16)^2=161057/160000\gt 1`$, contradicting the prior. Thus the entire feasible set lies strictly above height $`1/16`$.
3. For a candidate in the proposed plane, the gain in squared distance to any feasible point under the upward shift is $`z^2-(z-1/16)^2=z/8-1/256\gt 1/256`$. Apply this inequality at a farthest point from the shifted candidate to obtain the strict gain for the worst-case radius itself.

## Formal scope

Lean verifies the model maps, strict feasibility, existence of a center and the quantitative displacement estimate. It also proves that for an oblique projection on a real Hilbert space the norm prior and the distance-to-kernel prior give different sets at every positive radius. The note separately gives the reflection argument for orthogonal projections, attributed to the TruReTuring discussion. The counterexample addresses the relaxation to oblique projections while the observation still has orthonormal rows.

[Exclusion of every center from the proposed plane in Lean](lean/CenterLocation/Basic.lean#L293) · [Strict improvement in squared worst-case radius](lean/CenterLocation/Basic.lean#L282)

[Guide](GUIDE.pdf) · [Research note](chebyshev-center-location.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
