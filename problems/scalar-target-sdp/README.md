# A scalar target and the S-procedure

Foucart and Liao ask how to find the Chebyshev center for a nonidentity quantity of interest and suggest evaluating that quantity at the regularizer selected by their semidefinite program. This example refutes the proposed rule over the reals.

Take the unit disk in $`\mathbb R^2`$, observe the first coordinate with datum $`1`$ and tolerance $`1`$, and recover the scalar $`Q(x,z)=3x+4z`$. The feasible set is the right half disk. Its target image is $`[-4,5]`$, with unique center $`1/2`$ and minimax radius $`9/2`$.

The SDP attains its optimum. Every optimizing triple $`(c,d,t)`$ has $`5/6\lt u\lt 1`$ for $`u=c/(c+d)`$. Its estimate is $`3(1-u)\lt 1/2`$, so its worst-case absolute error exceeds $`9/2`$. This quantifier covers all possible choices among SDP optimizers.

## Where the SDP and the minimax estimate diverge

The constraints are $`x^2+z^2\le 1`$ and $`|x-1|\le1`$. The point $`(1/2,0)`$ satisfies both strictly, and the observation has an orthonormal row. On this fiber the target has minimum $`-4`$ at $`(0,-1)`$ and maximum $`5`$ at $`(3/5,4/5)`$. The upper bound follows from Cauchy–Schwarz. Convexity fills the interval between the endpoints. Any scalar estimate must cover both endpoints, which determines the center and radius directly.

Write $`s=c+d`$. Conjugating the first matrix block of the SDP reduces its positivity to $`9/s+16/c\le1`$. Completing a square in the second block gives $`t\ge d^2/s`$. At a fixed normalized weight $`u=c/s`$, both constraints are tight at the least objective. All choices $`0\lt u\le1`$ are realized, so the original optimum reduces to minimizing

```math
F(u)=(9+16/u)(u^2-u+1)=9u^2+7u-7+16/u.
```

This continuous function diverges at zero. Comparing its values with $`F(17/20)`$ rules out $`u\le5/6`$ and $`u=1`$. For the remaining values the weighted least-squares minimizer is $`(1-u,0)`$. At its target estimate, the right endpoint $`5`$ determines the worst-case error. The SDP value exceeds the squared error by exactly $`(1-u)(5u+16)/u\gt 0`$.

## What the counterexample settles

The feasible triple $`(25,5,5/6)`$ gives an estimate of exactly $`1/2`$, so the family of regularizers contains the minimax estimator. The obstruction concerns the choice of weights by the SDP objective. Lean checks the original blocks, the interval image, existence and location of every optimizer, the error identity and the feasible triple attaining the center. The wider question of computing centers for arbitrary nonidentity targets goes beyond this planar scalar instance. [Foucart and Liao, §5, Question 3](https://doi.org/10.1007/978-3-031-66497-7_1)

[Guide](GUIDE.pdf) · [Research note](scalar-target-sdp.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Strict displacement from the center at every SDP optimum](lean/SDPCenter.lean#L490).

The default build target is `SDPCenter`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
