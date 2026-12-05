# A lower bound on the second-order gap of Witsenhausen's problem at cheap control

We settle a one-sided case of Zhu's question on the second-order cheap-control rate in Witsenhausen's counterexample, the upper side of the exponent: for prior variance $`\sigma^2`$ with $`\sigma>1/2`$, the gap $`\sigma^2-J^\star(k)/k^2`$ is at least $`k^{\theta_3(\sigma)+\varepsilon}`$ for all small $`k`$, where $`\theta_3(\sigma)=32\sigma^2/(4\sigma^2-1)^2`$, so its exponent is at most $`\min(2,\theta_3(\sigma))`$. This improves the exponent $`2`$ of the known bound exactly when $`\sigma>(1+\sqrt2)/2`$. The problem comes from a list of open problems drawn from the research literature; the question is the item "second-order cheap-control asymptotics" in the conclusion of Zhu's paper, which asks for the rate at which the gap tends to zero. The optimal controllers of Witsenhausen's problem and the matching lower side of the exponent are not determined here. [Source paper, conclusion](https://arxiv.org/abs/2609.18992)

## Result

Let $`X_0\sim\mathcal N(0,\sigma^2)`$ with $`\sigma>0`$ and $`N\sim\mathcal N(0,1)`$ be independent, and $`k>0`$. For measurable $`f,g:\mathbb R\to\mathbb R`$ the cost of the two-stage problem, with first input $`f(X_0)-X_0`$ and second-stage estimate $`g`$ of $`f(X_0)`$ from $`f(X_0)+N`$, is

```math
J(f,g)=k^2\,\mathbb E\big[(f(X_0)-X_0)^2\big]+\mathbb E\big[(f(X_0)-g(f(X_0)+N))^2\big]\in[0,\infty].
```

Let $`J^\star(k)=\inf_{f,g}J(f,g)`$ and $`G^\star(k)=\sigma^2-J^\star(k)/k^2`$. Zhu proved $`J^\star(k)=\sigma^2k^2+o(k^2)`$, so $`G^\star(k)\to0`$ as $`k\downarrow0`$.

**Theorem.** (i) For every $`\sigma>0`$ and $`k>0`$, $`J^\star(k)<\infty`$ and $`G^\star(k)\ge\sigma^2k^2/(1+k^2)`$. (ii) For every $`\sigma>1/2`$ and $`\varepsilon>0`$ there is $`k_0>0`$ with $`G^\star(k)\ge k^{\theta_3(\sigma)+\varepsilon}`$ for $`0<k<k_0`$. Hence $`\limsup_{k\downarrow0}\ln G^\star(k)/\ln k\le2`$ for $`\sigma>0`$, and $`\le\min(2,\theta_3(\sigma))`$ for $`\sigma>1/2`$.

Part (i) is the bound of Wu and Verdú, with the same affine controller. "Rate" is read as the power exponent $`\lim\ln G^\star/\ln k`$; the theorem bounds it from above, and $`\theta_3(\sigma)<2`$ exactly when $`\sigma>(1+\sqrt2)/2`$.

## The three-level construction

- **Affine controllers.** With $`f(x)=cx`$ and $`g=0`$ the cost is $`(k^2(c-1)^2+c^2)\sigma^2`$. The choice $`c=k^2/(1+k^2)`$ gives $`J^\star(k)\le\sigma^2k^2/(1+k^2)`$, which is part (i).
- **Three levels.** Let $`f_a`$ send $`x`$ to $`a`$, $`0`$ or $`-a`$ according as $`x\ge a/2`$, $`|x|<a/2`$ or $`x\le-a/2`$. Let $`g`$ decode with the thresholds $`\pm z_0`$, $`0\le z_0\le a`$. Pointwise, the first-stage error saves at least $`2a`$ against $`x^2`$ whenever $`|x|\ge a/2+1`$. The second-stage error is at most $`a^2`$ when $`|N|\ge z_0`$ and at most $`4a^2`$ when $`|x|\ge a/2`$ and $`|N|\ge a-z_0`$.
- **Gaussian tails.** With $`\Pr(\mathcal N(0,s^2)\ge y)\ge e^{-(y+s)^2/(2s^2)}/3`$ and $`\Pr(|\mathcal N(0,s^2)|\ge y)\le2e^{-y^2/(2s^2)}`$ one gets

```math
G^\star(k)\ \ge\ \frac{2a}3\,e^{-(a/2+1+\sigma)^2/(2\sigma^2)}-\frac{2a^2e^{-z_0^2/2}+16a^2e^{-a^2/(8\sigma^2)-(a-z_0)^2/2}}{k^2}.
```

- **Two scales.** Put $`k=e^{-r^2}`$, $`a=Ar`$ with $`A`$ slightly above $`16\sigma^2/(4\sigma^2-1)`$, and $`z_0=a(4\sigma^2+1)/(8\sigma^2)`$. The gain term decays like $`e^{-A^2r^2/(8\sigma^2)}`$, while the loss term divided by $`k^2`$ decays faster. This gives $`G^\star(k)\ge k^{\theta_3+\varepsilon}`$ for all small $`k`$.

For $`\sigma=2`$: $`\theta_3(2)=128/225\approx0.57`$, the threshold is $`a=Ar`$ with $`A`$ above $`64/15`$, and $`z_0=17a/32`$. So the gap is at least $`k^{0.57+\varepsilon}`$ for small $`k`$, against $`k^2`$ from affine controllers.

## Formal verification

Lean proves both parts of the theorem, the exponent bounds, the crossover $`\theta_3(\sigma)<2\iff\sigma>(1+\sqrt2)/2`$ and every lemma and the proposition of the note. Here $`J`$ is a lower Lebesgue integral and $`J^\star`$ the infimum over measurable $`f,g`$. Zhu's leading-order result $`J^\star(k)=\sigma^2k^2+o(k^2)`$ and the bound of Wu and Verdú are cited, not formalized; the reading of Zhu's question and the attribution of part (i) to Wu and Verdú are ours. The exponent $`\theta_3`$ comes from the three-level construction of the note and is not taken from Zhu.

[Both parts of the theorem](lean/WitsenhausenRate/Main.lean#L92 "WitsenhausenRate.main") · [Exponent at most min(2, θ₃)](lean/WitsenhausenRate/Exponent.lean#L50 "WitsenhausenRate.exponent_min") · [The crossover at (1+√2)/2](lean/WitsenhausenRate/Exponent.lean#L59 "WitsenhausenRate.theta3_lt_two_iff") · [Cost bound of the three-level pair](lean/WitsenhausenRate/Three.lean#L101 "WitsenhausenRate.gap_three")

[Guide](GUIDE.pdf) · [Research note](witsenhausen-cheap-control-rate.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `WitsenhausenRate`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
