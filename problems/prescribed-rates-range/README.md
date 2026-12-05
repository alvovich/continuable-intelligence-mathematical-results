# Representation functions with prescribed rates: a limit of the range

We answer the question of Táfula exactly as he posed it, in the negative for every $`h\ge3`$: the range of his theorem on representation functions with prescribed rates of growth cannot be extended to $`(x\log x)^{1/h}\ll f(x)\ll x`$, because an explicit continuous regular function $`f`$ in that range is the counting function of no set $`A`$ whose $`h`$-fold representation function has order $`f(x)^h/x`$, for any positive coefficients. Táfula proves the existence of such sets in a smaller range and asks after his [Theorem 1.4](https://arxiv.org/abs/2405.01530v3) whether the range extends; the case $`h=2`$ of the extended range is settled in his paper.

## Result

For $`h\ge2`$, positive integers $`b_1,\dots,b_h`$ and $`A\subseteq\mathbb Z_{\ge0}`$, let $`r_{A,b}(n)`$ be the number of $`(k_1,\dots,k_h)\in A^h`$ with $`b_1k_1+\dots+b_hk_h=n`$, and $`A(x)=\#(A\cap[1,x])`$. Write $`g\asymp f`$ if $`cf(x)\le g(x)\le Cf(x)`$ for all large $`x`$. Táfula's Theorem 1.4 gives $`A`$ with $`A(x)\asymp f(x)`$ and $`r_{A,h}(n)\asymp f(n)^h/n`$ when $`(x\psi(x))^{1/h}\ll f(x)\ll\min\{(x\psi(x))^{1/(h-1)},x\}`$ for an increasing slowly varying $`\psi\gg\log x`$ and $`\int_1^xf(t)/t\,dt\asymp f(x)`$; he asks whether the range can be $`(x\log x)^{1/h}\ll f(x)\ll x`$.

**Theorem 1.** Let $`h\ge3`$, $`\beta=3001/(2000h)`$, $`\gamma=999/(2000h)`$, and $`f(x)=x^{\beta+\gamma\sin(\log\log x)}`$ for $`x>1`$, $`f(x)=1`$ for $`x\le1`$. Then $`f`$ is continuous, $`\frac1{1000}(x\log x)^{1/h}\le f(x)\le x`$ for $`x\ge e`$, $`\int_1^xf(t)/t\,dt\asymp f(x)`$, and there are no positive integers $`b_1,\dots,b_h`$ and no $`A\subseteq\mathbb Z_{\ge0}`$ with

```math
A(x)\asymp f(x)\qquad\text{and}\qquad r_{A,b}(\lfloor x\rfloor)\asymp f(x)^h/x .
```

The answer holds also in the form over the integers, with $`r_{A,b}(n)\asymp f(n)^h/n`$, since $`f(\lfloor x\rfloor)\le f(x)\le4f(\lfloor x\rfloor)`$ for $`x\ge2`$. The exponent of $`f`$ oscillates between $`1001/(1000h)`$ and $`2/h`$ on a doubly logarithmic scale.

## The obstruction

- **Pigeonhole.** With $`B=b_1+\dots+b_h`$, the $`A(M)^{h-1}`$ vectors with one coordinate $`0`$ and the others in $`A\cap[1,M]`$ have weighted sums in $`[0,BM]`$, so some value $`s`$ is hit at least $`A(M)^{h-1}/(BM+1)`$ times; putting any $`k_0\in A`$ into the empty coordinate turns these into representations of $`s+b_{i_0}k_0`$.
- **A necessary condition.** If $`f`$ grows between two powers and a set with both prescribed orders exists, then an element $`k_0`$ of $`A`$ lies in every interval $`(n,\lambda n]`$ for a fixed $`\lambda`$, and the pigeonhole bound gives $`f(m)^{h-1}/m\ll f(n)^h/n`$ uniformly for $`m\le n`$. So the ratio $`\frac{f(m)^{h-1}/m}{f(n)^h/n}`$ must stay bounded for $`x_0\le m\le n`$.
- **The oscillating example.** For $`f(x)=\exp\varphi(\log x)`$ with $`\varphi(u)=u(\beta+\gamma\sin\log u)`$ the slope $`\varphi'`$ stays in $`[\beta-2\gamma,\beta+2\gamma]`$, which gives continuity, power growth bounds and the regularity $`\int_1^xf(t)/t\,dt\asymp f(x)`$. At $`m_j=e^{u_j}`$ with $`u_j=e^{\pi/2+2\pi j}`$ the exponent is $`2/h`$, at $`n_j=e^{e^\pi u_j}`$ it is $`1001/(1000h)`$, and the ratio is at least $`e^{7u_j/30}\to\infty`$.

Whether the bounded-ratio condition, together with the extended range and regularity, suffices for the existence of such sets is the next question.

## Formal verification

Lean proves Theorem 1 with the order relations, the extended range and the regularity hypothesis stated with explicit constants and thresholds, the representation function as the cardinality of a set of coefficient vectors, and the conclusion for every positive coefficient vector and every set of natural numbers; it also proves the form over the integers, the pigeonhole lemma, the necessary condition and the properties of the oscillating function, including the attainment of both exponents. Táfula's Theorem 1.4, his question and the case $`h=2`$ are cited and lie outside Lean.

[No set prescribes the oscillating rate](lean/PrescribedRates/Main.lean#L240 "PrescribedRates.main") · [The form over the integers](lean/PrescribedRates/Integers.lean#L104 "PrescribedRates.main_integers") · [The necessary condition](lean/PrescribedRates/Necessary.lean#L12 "PrescribedRates.not_prescribes_of_unbounded") · [The pigeonhole lemma](lean/PrescribedRates/Counting.lean#L67 "PrescribedRates.exists_rep_ge")

[Guide](GUIDE.pdf) · [Research note](prescribed-rates-range.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PrescribedRates`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
