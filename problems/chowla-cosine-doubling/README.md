# The minimum of cosine sums with structured frequencies

We prove a precise form, stated by us, of a lower bound for the depth of cosine sums with structured frequencies: for a set $`A`$ of $`n`$ positive integers, $`\sum_{a\in A}\cos(2\pi ax)\le-c\,n^{1/3}`$ for some $`x`$ whenever a part of $`A`$ with at least $`\delta n`$ elements has doubling at most $`K`$, or the additive energy of $`A`$ is at least $`\delta n^3`$, or at least $`\delta n^2`$ pairs of elements of $`A`$ have their sum in $`A`$, where $`c>0`$ depends only on $`\delta`$ and $`K`$. For every nonempty $`A\subset\{1,\dots,N\}`$ the same sum takes a value at most $`-\frac1{180}(n^2/N)^{1/3}`$. Chowla conjectured that the minimum is at most $`-c\,n^{1/2}`$ for every set of $`n`$ positive integers (Chowla 1965, cited, not read, as quoted by Bedert, arXiv:2509.05260v3, p. 1); this is [Problem 510 on erdosproblems.com](https://www.erdosproblems.com/510), a page which since 27 November 2026 records the answer as no, after a registry entry of 26 November 2026, on the counterexample of the manuscript [A prime-square counterexample to Chowla's cosine conjecture](https://github.com/shengtongz/chowla-cosine-counterexample) (produced by the AI model Astra 6.2, prompted by S. Zhang; commit 23b05e1, November 2026), claimed with a Lean proof that we did not build. Our theorems concern the classes above only: for these classes the exponent $`1/2`$ is the next question, and for all sets the exponent $`1/4`$, up to a logarithm, is due to [Shankar, Theorem 1.1](https://arxiv.org/abs/2611.11144v1).

## Result

For a finite set $`A`$ of positive integers let $`f_A(x)=\sum_{a\in A}\cos(2\pi ax)`$, $`A+A=\{a+b:a,b\in A\}`$, and let the additive energy of $`A`$ be the number of quadruples $`(a,b,a',b')\in A^4`$ with $`a+b=a'+b'`$.

**Theorem 1.** For all $`\delta>0`$ and $`K`$ there is $`c>0`$ such that the following holds. Let $`A`$ be a nonempty finite set of positive integers and $`A'\subset A`$ with $`|A'|\ge\delta|A|`$ and $`|A'+A'|\le K|A'|`$. Then $`f_A(x)\le-c\,|A|^{1/3}`$ for some $`x`$.

**Theorem 2.** For every $`\delta>0`$ there is $`c>0`$ such that the following holds. Let $`A`$ be a nonempty finite set of positive integers. If

```math
|\{(a,b,a',b')\in A^4:a+b=a'+b'\}|\ge\delta|A|^3\qquad\text{or}\qquad|\{(a,b)\in A^2:a+b\in A\}|\ge\delta|A|^2,
```

then $`f_A(x)\le-c\,|A|^{1/3}`$ for some $`x`$.

**Theorem 3.** Let $`A`$ be a nonempty subset of $`\{1,\dots,N\}`$. Then $`f_A(x)\le-\frac1{180}\bigl(|A|^2/N\bigr)^{1/3}`$ for some $`x`$.

The constant $`c`$ in Theorems 1 and 2 depends only on $`\delta`$ and $`K`$, not on $`A`$ or on the size of its elements; Theorem 3 has an explicit constant. As the note compares, the bound $`-c\,|A|^{1/3}`$ for $`A\subset[1,2|A|]`$ when $`4|A|+1`$ is a prime follows from an assertion of Sanders, and Kolountzakis has a linear bound for $`A\subset[1,(2-\epsilon)|A|]`$, so Theorem 3 says most for $`2|A|\le N\le|A|^{5/4}`$.

For all sets, the manuscript cited above claims, with a Lean proof that we did not build, that for every $`\epsilon>0`$ and every $`N`$ there is a set $`A`$ with $`|A|\ge N`$ and $`f_A(t)>-\epsilon|A|^{1/2}`$ for all real $`t`$. For the sets of Theorems 1 and 2 the theorems above give the exponent $`1/3`$, and the exponent $`1/2`$ for these sets is the next question.

## How the proof works

- **Main inequality.** Put $`\beta=2f_A`$, the sum of the characters $`e^{2\pi ibx}`$ over $`b\in A\cup-A`$, and suppose $`\beta\ge-m`$. Convolution with $`\beta`$ is the orthogonal projection $`T`$ onto the trigonometric polynomials with frequencies in $`A\cup-A`$. For such a polynomial $`g`$ and $`u=|g|`$, writing $`g=\int(\beta(x-y)+m)g(y)\,dy`$ gives $`u\le Tu+m\|g\|_1`$, hence $`\|u-Tu\|_2^2\le m\|g\|_1^2`$: a shallow minimum makes $`|g|`$ almost a polynomial with the same frequencies.
- **Smoothing.** A nonnegative kernel $`\kappa\le S`$ of mean $`1`$ whose cosine coefficients at $`a\in A`$ are weights $`\varphi(a)\in[0,1]`$ turns $`\beta`$ into $`P=2\sum\varphi(a)\cos(2\pi ax)`$, with $`P\ge-m`$ and $`P(0)=D=2\sum\varphi(a)`$. Comparing $`P`$ with its translate to a point where $`P=D/2`$, the main inequality yields $`(\frac14-\frac\eta2)D\le3\sqrt{2\eta}\,D+6\sqrt{Sm^3}+8m^2`$, where $`2\sum\varphi(a)(1-\varphi(a))\le\eta D`$.
- **Kernels from sets.** For a finite set $`X`$ of integers, $`\kappa_X(y)=|X|^{-1}|\sum_{s\in X}e^{2\pi isy}|^2`$ has $`S=|X|`$ and weights $`\varphi_X(k)=|\{t\in X:t+k\in X\}|/|X|`$. For $`A\subset[1,N]`$ the interval $`X=\{0,\dots,1152N-1\}`$ gives $`\varphi_X(a)\ge1-\frac1{1152}`$, and the inequality fails when $`m=\frac1{90}(n^2/N)^{1/3}`$: this is Theorem 3.
- **A regular scale.** If $`A'`$ has doubling at most $`K`$, the Plünnecke–Ruzsa inequality and Ruzsa's covering lemma give $`E=A_0-A_0`$, $`A_0=A'\cup\{0\}`$, with polynomial growth $`|jE|\le j^p|E|`$, $`p`$ bounded in terms of $`K`$. Polynomial growth forces a scale $`s`$ where $`|(s+2r)E|\le(1+\varepsilon)|sE|`$, and a pigeonhole step over at most $`\lceil1/\varepsilon\rceil`$ scales makes few elements of $`A`$ lie in the transition zone. Then $`X=sE`$ has $`|X|\le C|A|`$, $`\varphi_X\ge1-\varepsilon`$ on $`A'`$ and small total variance, and the smoothing inequality gives Theorem 1.
- **Energy.** Large additive energy, or many pairs with sum in $`A`$, gives many pairs of $`A`$ whose difference lies in a set $`Z`$ with $`|Z|\le C|A|`$. The argument of Gowers for the Balog–Szemerédi theorem (both cited, not read; the note writes the argument out and Lean checks it) extracts $`A'\subset A`$ with $`|A'|\ge\frac\delta4|A|`$ and bounded doubling, and Theorem 1 applies.

For example, in the proof of Theorem 3 one has $`\eta=\frac1{1152}`$, $`\sqrt{2\eta}=\frac1{24}`$, $`D\ge2n(1-\frac1{1152})`$, $`6\sqrt{Sm^3}\le\frac6{25}n`$ and $`8m^2\le\frac{8}{8100}n`$; the smoothing inequality would then require $`(\frac18-\frac1{2304})\cdot2n\cdot\frac{1151}{1152}\le(\frac6{25}+\frac8{8100})n`$, that is about $`0.2489\,n\le0.2410\,n`$, which is false.

## Formal verification

Lean proves the four statements in the form given above: Theorem 1, Theorem 2 as two separate statements (energy and pairs with sum in $`A`$), and Theorem 3, with $`A`$ a finite set of natural numbers not containing $`0`$ and $`f_A`$ the finite sum of cosines. It also proves every lemma of the note: the main inequality, the smoothing inequality with its constants, the kernels $`\kappa_X`$ and their weights, polynomial growth of $`jE`$, the regular scale, and the Balog–Szemerédi lemma by Gowers's counting. Outside Lean, cited from the literature read: Theorems 1.1 and 1.3 of Shankar, Proposition 9.7 and Remark 9.8 of Bu, Khan, Yi, Jha, Chandupatla and Nagpal, Theorem 2 of Kolountzakis, the bound of Sanders for symmetric subsets of $`\mathbb Z/p\mathbb Z`$ and his remark that $`c=1/3`$ can be arranged, and the exponent $`1/4`$ of Yip for graphs. Cited, not read: Chowla's conjecture (as quoted by Bedert), and the works of Gowers and of Balog and Szemerédi to which the argument of Lemma 10 is credited. Argued in the note: the bound $`|A|^{1/3}`$ for $`A\subset[1,2|A|]`$ when $`4|A|+1`$ is a prime, from the assertion of Sanders, and the range $`2|A|\le N\le|A|^{5/4}`$ in which Theorem 3 says most. Reading of the source: the hypothesis of Theorem 1.3 of Shankar is, up to the value of $`\delta`$, the second hypothesis of Theorem 2. The counterexample for all sets is cited as a claim, with its Lean project, which we did not build.

[Small doubling of a part gives depth n^(1/3)](lean/ChowlaDoubling/Main.lean#L156 "ChowlaDoubling.main") · [Large additive energy](lean/ChowlaDoubling/Energy.lean#L116 "ChowlaDoubling.main_energy") · [Many pairs with sum in A](lean/ChowlaDoubling/Energy.lean#L68 "ChowlaDoubling.main_triples") · [The explicit bound on 1, …, N](lean/ChowlaDoubling/Interval.lean#L63 "ChowlaDoubling.main_interval") · [The smoothing inequality](lean/ChowlaDoubling/Core.lean#L358 "ChowlaDoubling.Smoothing.core")

[Guide](GUIDE.pdf) · [Research note](chowla-cosine-doubling.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ChowlaDoubling`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
