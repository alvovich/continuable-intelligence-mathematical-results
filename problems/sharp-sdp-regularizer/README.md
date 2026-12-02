# The sharp factor for the SDP regularizer

Foucart and Liao ask whether their semidefinite-programming regularizer approximates optimal recovery within a universal constant. At every attained SDP optimum in the setting below, the recovery error is at most twice the minimax radius for every linear quantity of interest $`Q`$. A family of scalar instances makes the universal factor of two sharp.

Let $`K`$ be the nonempty feasible set defined by the model and data bounds. If $`x`$ minimizes the weighted least-squares objective at the optimal weights, then $`Qx=Qw`$ for some $`w\in K`$. Consequently,

```math
\sup_{v\in K}\lVert Qv-Qx\rVert\le 2\mathop{\mathrm{rad}}\nolimits(Q(K)).
```

For every $`0\lt g\lt 1`$ the note gives a one-dimensional instance with attained optimum and error-to-radius ratio exactly $`2/(1+g)`$. The ratios approach two as $`g`$ decreases to zero. The Lean project also proves attainment under joint strict feasibility and gives a planar example with an unattained infimum.

## Why an optimum gives a feasible target

Take finite-dimensional real Hilbert spaces, linear maps $`P,L,Q`$ and $`\ker P\cap\ker L=\{0\}`$. Set $`a(x)=\lVert Px\rVert^2`$, $`b(x)=\lVert Lx-y\rVert^2`$ and take the nonempty fiber $`K=\{a\le R,\ b\le S\}`$ with $`R,S\gt 0`$. For nonnegative weights $`c,d`$ let $`m(c,d)=\min_x(ca(x)+db(x))`$. Minimizing out the auxiliary scalar in the block constraint gives the weight objective $`cR+dS-m(c,d)`$, subject to $`cP^*P+dL^*L\succeq Q^*Q`$.

Increasing either weight preserves domination. At an optimal weight pair, perturbing the first weight upwards and passing to a limit of weighted minimizers yields a minimizing representative satisfying the first residual bound when the second weight is positive. Joint residual sublevels are compact by the common-kernel assumption. Interchanging the two weights supplies the corresponding second bound.

The midpoint identity for two minimizers makes their positively weighted features identical. Domination then makes their targets equal, including when the weighted operator is singular. The note treats zero weights separately to obtain a representative in $`K`$ for each optimal target. Taking distances via a center of an enclosing ball now bounds the error by twice its radius. An infimum over enclosing radii gives the stated constant.

## Sharpness and attainment

The scalar sharpness example has feasible interval $`[y-1,A]`$, with $`A\gt 1`$ and $`y=\sqrt{A^2-1}`$. Its unique optimal weights are $`c=0,d=1`$, so the estimate is $`y`$ and the error is one. Its radius is $`(A+1-y)/2`$. This gives ratios tending to two even at attained optima. A separate planar example has positive radius and an unattained SDP infimum.

Lean verifies the factor, scalar examples and joint-strict-feasibility attainment. The note supplies a tangency argument for attainment when each constraint can be made strict individually. [Foucart and Liao, §5, Question 4](https://doi.org/10.1007/978-3-031-66497-7_1)

[Guide](GUIDE.pdf) · [Research note](sharp-sdp-regularizer.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Universal factor-two error bound](lean/SharpSDPRegularizer/Bounds.lean#L35).

The default build target is `SharpSDPRegularizer`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
