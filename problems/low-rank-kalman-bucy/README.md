# Exact subspace tracking and estimation error in a low-rank Kalman–Bucy filter

K. Ohki proposed an Oja-flow low-rank filter for linear time-varying systems and left its estimation accuracy for further analysis (arXiv:2607.29034v1, §5). This note asks whether exact tracking of the dominant direction controls the actual covariance of the estimation error. [Source paper](https://arxiv.org/abs/2607.29034v1)

An explicit three-dimensional periodic plant is uniformly completely observable and controllable. For the specified initial data, the rank-one filter tracks its dominant direction exactly for every Oja parameter $`\varepsilon\gt 0`$. Its lifted covariance and the optimal covariance both stay bounded, while the actual error covariance satisfies $`\lVert V(t)\rVert\ge e^{2t}`$ for every $`t\ge0`$.

The note also gives a finite-horizon certificate for a chosen gain. Given an exponential decay estimate for the implemented drift, the Riccati residual of the lifted covariance and its initial discrepancy yield an explicit bound on the actual covariance excess. The certificate requires the smallness test of Proposition 2 and equal initial actual and optimal covariances.

## How the example separates the two covariances

For the plant $`dx=A(t)x\,dt+G\,dw`$, $`dy=Cx\,dt+dv`$, take independent standard Wiener noises and an independent standard Gaussian initial state. Both estimates start at zero. The drift rotates a two-dimensional block while fixing $`e_1`$, which is a common right and left eigenvector of the drift. Both Oja vector fields vanish there. The rank-one Riccati equation reduces to $`p'=2p+1-p^2`$, $`p(0)=1`$, so $`1\le p(t)\le1+\sqrt 2`$. This accounts for the bounded covariance reported by the rank-one filter.

The rotating complement contains a vector $`u(t)`$ orthogonal to the implemented gain, with constant squared norm five. Its directional variance $`\nu=u^{\mathsf T}Vu`$ satisfies $`\nu'\ge 2\nu`$ and $`\nu(0)=5`$. Thus the actual state error grows exponentially despite exact tracking. Derivatives of the output and input give nonsingular observation and control tests. Periodicity converts positivity of the resulting finite-window Gramians to uniform bounds.

For the certificate, propagate the Riccati discrepancy under the implemented drift. Its residual supplies a forcing term, and its quadratic term yields a scalar barrier with a smaller root. Given $`\|\Phi_F(t,s)\|\le Me^{-\alpha(t-s)}`$ on $`[0,T]`$, put $`\mu=M^2(1-e^{-2\alpha T})/(2\alpha)`$, $`h=M^2\|X(0)-P(0)\|+\mu\|\mathcal R\|_\infty`$ and $`b=\mu\|C^{\mathsf T}C\|_\infty`$. Here $`X`$ is the lifted covariance, $`P`$ is optimal, and $`\mathcal R`$ is the full Riccati residual of $`X`$. If $`4bh\lt 1`$ and $`V(0)=P(0)`$, the bound is $`\|V-P\|_\infty\le\mu\|C\|_\infty^2[2h/(1+\sqrt{1-4bh})]^2`$.

## Formal scope

Lean checks the stochastic directional divergence, bounded optimal covariance, uniform Gramians and residual certificate. The transition estimate must be established for the implemented gain on the specified horizon. The counterexample answers the tracking implication for this filter. The positive certificate gives a test for individual implementations.

[Exponential lower bound on the actual covariance in Lean](lean/LowRankFiltering/StochasticWitness.lean#L95)

[Guide](GUIDE.pdf) · [Research note](low-rank-kalman-bucy.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
