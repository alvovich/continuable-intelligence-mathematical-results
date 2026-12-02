# Order convexity of exact atomic masses in a two-site moment problem

Mädler and Schmüdgen asked when the masses of positive matrix measures with prescribed moments form an order-convex set (*Linear Algebra and its Applications* **702**, Question 6.15). On two sites with a total trace budget $`T`$ and one Hermitian local test $`H`$, the feasible masses at the first site are [Source paper](https://arxiv.org/abs/2311.10179)

```math
\mathcal S(H,T,c)=\{A\succeq0:\mathop{\mathrm{tr}}\nolimits A\le T,\ \mathop{\mathrm{tr}}\nolimits(HA)=c\}.
```

Order convexity requires every matrix between two feasible masses in the Löwner order to be feasible. If $`H`$ is positive or negative semidefinite, this holds for every $`T,c`$. If $`H`$ is indefinite and $`T\gt 0`$, it holds exactly when $`c`$ lies outside the open interval $`(T\lambda_{\min}(H),T\lambda_{\max}(H))`$. For every $`c`$ inside this interval the proof constructs positive definite feasible endpoints $`A,B`$ and an infeasible rank-one increment $`A+uu^*\preceq B`$. This classifies the two-site, one-local-test case for matrices of arbitrary size.

## Proof and smallest witness

The mass at the second site can absorb any unused nonnegative trace. This reduces the original measure problem to the matrix set above. For a semidefinite $`H`$ of either sign, the trace pairing with $`H`$ is monotone in the appropriate direction. Between two feasible endpoints the pairing is therefore fixed at $`c`$, and the trace budget is preserved.

For indefinite $`H`$, suppose a feasible $`A`$ has trace strictly below $`T`$. Choose unit eigenvectors on which $`H`$ has opposite signs. Scale their positive rank-one matrices $`D,E`$ so that $`\mathop{\mathrm{tr}}\nolimits(H(D+E))=0`$ while $`\mathop{\mathrm{tr}}\nolimits(HD)\gt 0`$. Rescale both to fit the unused trace. Now $`A`$ and $`A+D+E`$ are feasible, whereas $`A+D`$ changes the prescribed datum. Conversely, if every feasible mass uses the entire budget, comparable feasible endpoints must coincide. The spectral inequalities $`\lambda_{\min}(H)\mathop{\mathrm{tr}}\nolimits A\le\mathop{\mathrm{tr}}\nolimits(HA)\le\lambda_{\max}(H)\mathop{\mathrm{tr}}\nolimits A`$ force saturation at the endpoints of the stated interval. In its interior a small multiple of the identity plus a suitable extremal rank-one mass gives strict trace slack.

The smallest example uses $`H=\mathop{\mathrm{diag}}\nolimits(1,-1)`$, $`T=2`$ and $`c=0`$. The matrices $`I_2/4`$ and $`3I_2/4`$ are feasible. The intermediate matrix $`\mathop{\mathrm{diag}}\nolimits(1/2,1/4)`$ violates the local test. Under a uniformly positive definite test, failure needs at least two sites, matrix size two and a two-dimensional test space. The example attains all three minima.

## Formal scope

Lean checks the classification, the witness and the minimality theorem for actual positive matrix measures. It also verifies the general rank-one increment criterion for order convexity of Hermitian sets. The argument decomposes each positive difference into rank-one summands. The project gives an executable decision for finite-site rational and real-algebraic inputs. The simple interval formula specifically uses the two-site trace budget and single local test.

[Spectral criterion for order convexity in Lean](lean/OrderConvexMasses/Spectral.lean#L125)

[Guide](GUIDE.pdf) · [Research note](order-convexity-of-exact-masses.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
