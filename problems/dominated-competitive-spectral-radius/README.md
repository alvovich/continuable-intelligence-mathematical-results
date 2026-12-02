# Finite-horizon bounds for the competitive spectral radius

In each round Min chooses $`A`$ and then Max chooses $`B`$ from nonempty compact sets of invertible real matrices. Let $`V_n`$ be the value with payoff $`\log\lVert A_1 B_1\cdots A_n B_n\rVert`$. Suppose that for every product $`P`$ of $`n`$ round matrices $`AB`$, the singular values satisfy $`\sigma_2(P)\le D\theta^n\sigma_1(P)`$ for fixed $`D\gt 0`$ and $`0\lt \theta\lt 1`$.

In a Hausdorff neighbourhood of the action sets there is a common $`0\lt \kappa\lt 1`$ such that every nearby game has a log growth rate $`\rho`$ satisfying

```math
\frac{V_n+2\log\kappa}{n}\le\rho\le\frac{V_n}{n}\qquad(n\ge1).
```

The log rate is locally Lipschitz in the two action sets, with an explicit constant in the note. Both infinite-horizon values equal $`\rho`$. This treats the joint 1-domination case of the two-player continuity question of Akian, Gaubert, Marchesini and Morris (IEEE CDC 2025, Section VI).

## From product growth to the game value

1. For $`d\ge2`$, joint domination gives a common compact neighbourhood $`K`$ of the round products and a nonempty invariant set of nonzero vectors on which each product $`P`$ grows by at least $`\kappa\lVert P\rVert`$ times the vector norm. Invariance allows this estimate to be applied twice, giving $`\lVert PQ\rVert\ge\kappa^2\lVert P\rVert\lVert Q\rVert`$ for two words over $`K`$.
2. Logarithms turn concatenation into addition with an error between $`-c`$ and zero, where $`c=-2\log\kappa`$. The ordered choices of the two players preserve both bounds. Applying the subadditive limit argument to $`V_n`$ and to $`c-V_n`$ gives the stated enclosure. Repeating approximate optimal policies in blocks controls the unfinished final block and yields uniform strategies for both players.
3. Let $`m=\min_{M\in K}\lVert M\rVert`$. Replacing one round factor $`M`$ by $`M'`$ changes the log payoff by at most $`\lVert M-M'\rVert/(\kappa^4m)`$, regardless of the prefix and suffix. Match each player's actions in the Hausdorff metric, telescope over the word, and use backward induction on the ordered game. With $`L_A,L_B`$ bounding the action norms, the change in $`\rho`$ is at most $`(L_B d_H(\mathcal A,\mathcal A')+L_A d_H(\mathcal B,\mathcal B'))/(\kappa^4m)`$.

## Formal scope

Lean derives the product growth control from domination of the round matrices and proves the enclosure, strategies and two-set perturbation bound. Uniform value for compact invertible actions was already established in earlier work. The quantitative continuity conclusion here requires joint 1-domination.

[Source question](https://arxiv.org/html/2505.22468v1) · [Earlier uniform-value theorem](https://arxiv.org/abs/2410.21097v3)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](dominated-competitive-spectral-radius.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Finite-horizon and perturbation bounds in Lean](lean/DominatedMatrixGames/CompetitiveProducts.lean#L41)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
