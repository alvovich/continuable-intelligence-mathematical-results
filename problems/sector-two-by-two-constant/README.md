# An inequality for the two-by-two constant of a sector

We settle the case of the printed formula in the last sentence of Remark 5.16 of Putinar and Tsikalas: for every half-angle $`0\lt\alpha\lt\pi/4`$ the supremum over $`y\gt0`$ of the function they quote as the constant of $`2\times2`$ matrices with numerical range in the sector $`\overline{S_\alpha}`$ is at most $`\sqrt{3/(1+8\alpha^2/\pi^2)}`$, hence smaller than their lower bound $`2^{1-2\alpha/\pi}`$ for the constant of all operators. They write: "For $`0<\alpha<\pi/4`$, numerical computations indicate that it is below $`2^{1-2\alpha/\pi}`$" [Source paper, Remark 5.16](https://arxiv.org/abs/2611.01503v2). The problem comes from a list of open problems drawn from the research literature. The identification of the supremum with the $`2\times2`$ constant is quoted there from Crouzeix 2004 (cited, not read; as quoted by arXiv:2611.01503v2, Remark 5.16); the theorem concerns the printed formula, and nothing here concerns matrices or the optimal constant of the sector, which Putinar and Tsikalas call unknown. A companion page shows a $`3\times3`$ matrix above this supremum at $`\alpha=\pi/16`$.

## Result

For $`0\lt\alpha\lt\pi/4`$ and $`y\gt0`$ put

```math
\varphi_\alpha(y)=\tanh\frac{\pi y}4\;\frac{\sin\alpha+\sqrt{\sin^2\alpha+\sinh^2(\alpha y)}}{\sinh(\alpha y)},\qquad
b(\alpha)=\sqrt{\frac3{1+8\alpha^2/\pi^2}} .
```

**Theorem.** Let $`0\lt\alpha\lt\pi/4`$. Then $`\varphi_\alpha(y)\le b(\alpha)`$ for all $`y\gt0`$, and $`b(\alpha)\lt2^{1-2\alpha/\pi}`$. Hence $`\sup_{y\gt0}\varphi_\alpha(y)\lt2^{1-2\alpha/\pi}`$.

So the sentence of Remark 5.16 holds for the supremum in the formula. At the end point $`\alpha=\pi/4`$ both $`b(\alpha)`$ and $`2^{1-2\alpha/\pi}`$ equal $`\sqrt2`$, so the strict inequality cannot extend there. If the formula is the $`2\times2`$ constant, as Putinar and Tsikalas quote, then for openings below a right angle $`2\times2`$ matrices do not reach the lower bound $`2^{1-2\alpha/\pi}`$, which therefore needs larger matrices.

## How the proof works

Write $`\delta=2\alpha/\pi\in(0,\frac12)`$, so $`b(\alpha)^2=3/(1+2\delta^2)`$.

- **A trigonometric bound.** $`\sin\alpha\le b(\alpha)\,\delta`$: for $`\alpha\le33/64`$ from $`\sin\alpha\le\alpha`$, and near $`\pi/4`$ from a cubic Taylor bound in $`\varepsilon=\pi/2-2\alpha`$.
- **The exponential bound.** $`3\lt2^{2-2\delta}(1+2\delta^2)`$, from $`e^x\ge1+x+\frac12x^2`$ with $`x=2(\frac12-\delta)\ln2`$.
- **Comparison of Taylor coefficients.** For $`0\lt\delta\le1`$, $`u\gt0`$, $`u^2(1+2\delta^2)\ge3`$, $`3u^2\ge5`$ and $`\sigma\le u\delta`$, for all $`X\gt0`$

  ```math
  2\sigma\sinh X\le\sinh(\delta X)\Bigl(\bigl(u-\tfrac1u\bigr)\cosh X+u+\tfrac1u\Bigr).
  ```

  Using $`2\sinh(\delta X)\cosh X=\sinh((1+\delta)X)-\sinh((1-\delta)X)`$, the difference is a series in odd powers of $`X`$ whose coefficients are nonnegative: the first by $`\sigma\le u\delta`$, the third by $`u^2(1+2\delta^2)\ge3`$, and the others by $`(1+\delta)^m-(1-\delta)^m\ge2m\delta`$ and $`3u^2\ge5`$.
- **Back to the formula.** With $`u=b(\alpha)`$, $`\sigma=\sin\alpha`$, $`x=\pi y/4`$, $`X=2x`$ and $`S=\sinh(\alpha y)`$, the inequality reads $`2u\sigma\sinh x\cosh x\le S(u^2\cosh^2x-\sinh^2x)`$. It gives $`uS\cosh x\ge\sigma\sinh x`$ and $`(\sigma^2+S^2)\sinh^2x\le(uS\cosh x-\sigma\sinh x)^2`$; taking roots, $`\sinh x\,(\sigma+\sqrt{\sigma^2+S^2})\le uS\cosh x`$, which is $`\varphi_\alpha(y)\le u`$.

At $`\alpha=\pi/8`$ (our substitution): $`b(\pi/8)=\sqrt{8/3}\approx1.6330`$ and $`2^{3/4}\approx1.6818`$, while the formula tends to $`\pi\sin\alpha/(2\alpha)\approx1.5307`$ as $`y\to0`$, as Putinar and Tsikalas note.

## Formal verification

Lean proves the theorem for every $`0\lt\alpha\lt\pi/4`$, including that the values $`\varphi_\alpha(y)`$, $`y\gt0`$, are bounded above with supremum below $`2^{1-2\alpha/\pi}`$, together with the three lemmas, the Taylor comparison, the values at $`\pi/4`$ and the positivity of $`\varphi_\alpha`$. Not claimed in Lean: that the supremum is the constant of the sector for $`2\times2`$ matrices (Crouzeix 2004, cited, not read; as quoted by arXiv:2611.01503v2, Remark 5.16), any statement about matrices or operators, and the optimal constant of the sector.

[Main theorem: the supremum is at most b(α) and below 2^(1−2α/π)](lean/SectorTwo/Main.lean#L248 "SectorTwo.main") · [The pointwise bound by b(α)](lean/SectorTwo/Main.lean#L172 "SectorTwo.phi_le") · [Comparison of Taylor coefficients](lean/SectorTwo/Main.lean#L108 "SectorTwo.taylor_sign") · [The exponential inequality](lean/SectorTwo/Main.lean#L71 "SectorTwo.three_lt")

[Guide](GUIDE.pdf) · [Research note](sector-two-by-two-constant.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SectorTwo`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
