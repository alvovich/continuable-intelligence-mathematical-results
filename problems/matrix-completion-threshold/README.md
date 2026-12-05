# The threshold for spurious solutions in a family of matrix completion problems

We prove the threshold conjecture of Zhang, Yalcin, Lavaei and Sojoudi for their family of rank-one matrix completion instances exactly as they posed it, and we decide their Conjecture 1 as printed. In the instance with weight $`1`$ on the diagonal and the edges of a graph and weight $`\varepsilon`$ inside a maximum independent set of $`m`$ vertices, a spurious second-order critical point exists if and only if $`\varepsilon\le\tau(m)`$. Here $`\tau(m)=\frac1{m+1}`$ for even $`m`$ and $`\tau(m)=\frac1{m+1}+o(\frac1m)`$ for odd $`m`$, given by a cubic equation. The authors conjecture that there are spurious solutions for $`\varepsilon\lt(m+1)^{-1}+o(m^{-1})`$ and none above [Source paper, after Theorem 3.5, and Conjecture 1](https://arxiv.org/abs/2204.02364). Their Conjecture 1 holds, as printed, exactly for $`\epsilon\gt\frac12`$, and elementary examples with $`n=2`$ show that it fails for $`\epsilon\le\frac12`$.

## Result

The problem minimizes $`f(u)=\sum_{i,j}C_{ij}(u_iu_j-u_i^*u_j^*)^2`$ over $`u\in\mathbb R^n`$. Let $`G`$ be a graph on $`n\ge1`$ vertices and $`S`$ an independent set of maximum size $`m`$. The instance $`C^\varepsilon`$ has, up to normalization, weight $`1`$ on the diagonal and on edges, $`\varepsilon\in[0,1]`$ between distinct vertices of $`S`$, and $`0`$ elsewhere, with $`u^*_i=\frac1m`$ on $`S`$ and $`0`$ off $`S`$. A spurious second-order critical point satisfies the first- and second-order necessary conditions and has $`uu^{\mathsf T}\ne u^*u^{*\mathsf T}`$.

**Theorem 1.** There is a sequence $`\tau(m)`$ such that for all such $`G`$, $`S`$, $`\varepsilon`$:
- a spurious second-order critical point exists if and only if $`\varepsilon\le\tau(m)`$;
- for $`\varepsilon\lt\tau(m)`$ there is a spurious local minimum.

Here $`m(\tau(m)-\frac1{m+1})\to0`$. For even $`m`$, $`\tau(m)=\frac1{m+1}`$. For odd $`m\ge3`$, $`0\lt\tau(m)\lt\frac1{m+1}`$ and

```math
(1-(m+1)\tau(m))^3=\tau(m)^2\bigl(7-(m+7)\tau(m)\bigr).
```

For $`m=1`$ there are no spurious second-order critical points.

**Theorem 8.** Replace the condition $`\mathbb D_C(u^*)\ge\Gamma`$ of Conjecture 1 by the stronger condition that $`u^*`$ is within $`\ell_1`$-distance $`1/\Gamma`$ of a degenerate instance with the same weights. Then a constant $`\Gamma(\epsilon)`$ as in the conjecture exists if and only if $`\epsilon\gt\frac12`$, and the note shows the same for the printed condition. Moreover, fixed $`2\times2`$ weights in $`\{0\}\cup[\frac13,1]`$ admit non-degenerate instances arbitrarily close to degenerate ones without spurious local minima.

## How the proof works

- **Reduction to $`S`$.** At a critical point $`u_i=0`$ off $`S`$. With $`x_i=mu_i`$ on $`S`$, every coordinate is a root of one depressed cubic $`\varphi(t)=(1-\varepsilon)t^3+(\varepsilon P-(1-\varepsilon))t-\varepsilon s`$, where $`P=\sum x_i^2`$ and $`s=\sum x_i`$. The Hessian becomes an explicit quadratic form $`Q`$.
- **Two values only.** Three different roots would contradict the second-order condition at the middle one. A spurious point therefore takes two values $`a`$ on $`\frac{1+\theta}2m`$ indices and $`c`$ on the rest.
- **The determinant.** With $`h=a+c`$, $`d=a-c`$ and $`z=\varepsilon m/(1-\varepsilon)`$, a polynomial identity evaluates the determinant of $`Q`$ on vectors constant on the two groups as a positive multiple of $`1-z-3h^2`$. Nonnegativity gives $`\varepsilon(m+1)\le1`$. For odd $`m`$, where $`|\theta|\ge\frac1m`$, a second identity turns it into $`\varepsilon^2(7-(m+7)\varepsilon)\le(1-(m+1)\varepsilon)^3`$.
- **Construction below the threshold.** An intermediate value argument solves the two-value equations with $`d\gt3h`$ and $`3h^2\le1-z`$, with groups of sizes $`\lceil m/2\rceil`$ and $`\lfloor m/2\rfloor`$. This yields a spurious second-order critical point, and a local minimum when the inequalities are strict.
- **Conjecture 1.** For $`\epsilon\le\frac12`$, the weights $`\mathop{\mathrm{diag}}\nolimits (\frac12,\frac12)`$ with $`u^*=(1,0)`$ lie arbitrarily close to degenerate instances but have no spurious local minimum. For $`\epsilon\gt\frac12`$ a single weight equal to $`1`$ is the only possibility, and spurious minima always exist when $`n\ge2`$.

For $`m=2`$ and $`\varepsilon\le\frac13`$ the spurious point has $`x=(a,-a)`$ with $`a=\sqrt{(1-\varepsilon)/(1+\varepsilon)}`$. For $`m=3`$ the threshold is the root of $`(1-4t)^3=t^2(7-10t)`$, which lies between $`0.133`$ and $`0.134`$, well below $`\frac14`$.

## Formal verification

Lean proves Theorem 1 with the threshold sequence and both directions for all graphs, independent sets and $`\varepsilon\in[0,1]`$. It also proves Theorem 8 with the condition of the stronger form, the reduction, the determinant identities, both propositions and the local-minimum criterion. Outside Lean are the literature remarks: the authors' earlier bounds, their numerical thresholds and the restricted isometry remark, which are cited, and our reading of their Theorem 4.4, which the examples do not concern. The note's transfer of Theorem 8(a) to the printed condition $`\mathbb D_C(u^*)\ge\Gamma`$ is argued in its proof.

[Exact threshold for spurious points](lean/CompletionThreshold/Main.lean#L155 "CompletionThreshold.main") · [Conjecture 1 holds exactly for ε > 1/2](lean/CompletionThreshold/Complexity.lean#L311 "CompletionThreshold.mainComplexity") · [No spurious point above the threshold](lean/CompletionThreshold/Reduce.lean#L220 "CompletionThreshold.below_of_spurious") · [Spurious points below the threshold](lean/CompletionThreshold/Main.lean#L17 "CompletionThreshold.exists_spurious")

[Guide](GUIDE.pdf) · [Research note](matrix-completion-threshold.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CompletionThreshold`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
