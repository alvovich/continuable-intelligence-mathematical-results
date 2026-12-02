# The regret cost of Lipschitz posterior responses

Tang, Subramanian and Teneketzis give a two-stage zero-sum signaling game whose unique equilibrium requires different reactions to two signals inducing the same posterior (*Information Compression in Dynamic Games*, Example 8). This note quantifies the cost of requiring the receiver’s mixed action to depend only on that posterior. [Source paper](https://doi.org/10.1007/s13235-025-00663-1)

For a signaling reward $`0\lt c\lt 1/3`$, let $`\rho_c(L)`$ be the infimum, over profiles admitting an $`L`$-Lipschitz posterior response, of the maximum of the two players’ unilateral regrets, where each player may deviate using the full history. With unrestricted posterior responses the infimum is zero and is approached by profiles converging to the equilibrium. For every finite $`L\ge0`$ the constrained infimum is positive, and its sharp asymptotic coefficient is

```math
\lim_{L\to\infty}L\rho_c(L)=3c(1/3-c).
```

The proof gives lower bounds for every admissible profile and constructs a response attaining regret $`3c(1/3-c)/(L-6c)`$ for $`L\gt 12c`$.

## Proof of the upper and lower bounds

Let $`a,b`$ be the two sender probabilities and $`r,s`$ the receiver’s action probabilities after the two signals. The unique equilibrium has $`(a,b)=(1/3,2/3)`$ and $`(r,s)=(1/3-c,1/3+c)`$. Both signals induce the same posterior $`1/3`$, yet their actions are separated by $`2c`$. A posterior response assigns a single value to that common input, which excludes the equilibrium from the restricted class.

To approximate it, keep the receiver’s two equilibrium actions and move the sender to $`(1/3+t,2/3+t/2)`$ with $`0\lt t\lt 2/3`$. Bayes’ rule gives posteriors $`1/3`$ and $`1/3+t/(2+3t)`$. A straight line between the required actions, clamped outside the interval, has the least possible slope magnitude $`4c/t+6c`$. The sender has zero regret and the receiver’s regret is $`3(1/3-c)t/4`$. Solving the slope constraint for $`t`$ gives the explicit upper bound quoted above.

For the reverse estimate, maximizing unilateral deviations on the full strategy squares yields linear bounds on each player’s distance from the unique saddle in terms of the maximum regret. Small regret forces the two responses close to their separated equilibrium values and the Bayes posteriors close together. An $`L`$-Lipschitz map can bridge that output gap only if $`L`$ times the posterior separation is large enough. Applying this estimate on the scale of the constructed upper bound gives the same limiting coefficient from below. For any finite $`L`$, writing $`\delta=1/3-c`$, the explicit lower estimate is

```math
\rho_c(L)\ge \min\left\{\frac{\delta}{16},\frac{2c}{12+16L/(9\delta)}\right\}.
```

## Formal scope

Lean derives the payoff and Bayes posteriors, computes the exact best deviations, and identifies the infimum with actual achievable profile regrets before taking its limit. Posterior constraints apply on signals of positive probability. The result gives an ex ante unilateral-regret law for this game. Existence questions for information compression in general dynamic games have a wider scope.

[Sharp limit for the least regret in Lean](lean/PosteriorRegret.lean#L870)

[Guide](GUIDE.pdf) · [Research note](posterior-compression-regret.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
