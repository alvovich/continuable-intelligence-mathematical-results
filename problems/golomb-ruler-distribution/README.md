# Gaps and distribution of dense Golomb rulers

We prove Conjecture 4.1 of Carter, O'Bryant and Tao on the largest gap and the uniform distribution of dense Golomb rulers exactly as they posed it in the form of their Theorems 2.4 and 2.5, for each fixed strong WT-triple, with the constants $`\sqrt8`$ of those theorems replaced by $`2`$. Their paper [On the diameter and distribution of Sidon sets, Conjecture 4.1](https://arxiv.org/abs/2610.36207v1) proves the bounds with $`\sqrt{8\beta(\alpha+\upsilon)}`$ and $`\sqrt{8\alpha\beta}`$ and suspects that a variant of the argument saves the factor $`\sqrt2`$. The constants $`C`$ below depend on the triple; uniformity in the triple is the next question.

## Result

For an integer $`\gamma\ge1`$, a finite set $`A`$ of integers is a $`\gamma`$-Golomb ruler if every $`d\ne0`$ has at most $`\gamma`$ representations $`d=a-a'`$ with $`a,a'\in A`$; for $`\gamma=1`$ this is a Sidon set. A strong WT-triple $`(\upsilon,\alpha,\beta)`$ (Definition 2.1 of the source) consists of positive numbers for which there are $`\sigma\ge2\upsilon`$ and random nonnegative functions $`w`$ on $`[0,\upsilon]`$ and $`t`$ on $`[-\upsilon,\sigma]`$ with $`t=1`$ on $`(0,\sigma-\upsilon)`$, $`\int w=1`$, $`\mathbb E\|t\|_2^2\le\sigma+\alpha`$, $`\mathbb E\|w\|_2^2\le\beta`$ and $`\mathbb E[(w*t)(x)]\ge1`$ for $`0<x<\sigma`$. Fix $`\gamma`$, a strong WT-triple and a real $`b`$.

**Theorem 1.** There is $`C`$ such that for every $`\gamma`$-Golomb ruler $`A=\{a_1<\dots<a_k\}`$ with $`a_k-a_1\le(k^2-bk^{3/2})/\gamma`$,

```math
\max_{1\le i<k}(a_{i+1}-a_i)\le\bigl(2\sqrt{\beta(\alpha+\upsilon)}-b\bigr)\frac{k^{3/2}}{\gamma}+C .
```

**Theorem 2.** Let $`0<\delta\le\frac12`$. There is $`C`$, depending also on $`\delta`$, such that for every $`\gamma`$-Golomb ruler $`A=\{0=a_1<\dots<a_k\}`$ with $`a_k\le(k^2-bk^{3/2})/\gamma`$ and every $`\ell`$ with $`1\le\ell\le k`$ and $`\min\{\ell,k-\ell\}\le\delta(k+1)`$,

```math
\Bigl|a_\ell-\frac{\ell}{k}a_k\Bigr|<k^{7/4}\,\frac{\sqrt{\delta(1-\delta)}}{\gamma}\sqrt{2\sqrt{\alpha\beta}-b}+Ck^{3/2},
```

where the last root is $`0`$ if $`b>2\sqrt{\alpha\beta}`$.

The error in Theorem 1 is $`O(1)`$ rather than $`O(k)`$, and no lower bound on $`k`$ is assumed. For Sidon sets and the triple $`(1,1,1)`$ (with $`w=1_{[0,1]}`$, $`t=1_{[-1,2]}`$) the gaps are at most $`(2\sqrt2-b)k^{3/2}+O(1)`$.

## How the proof works

- **One Cauchy–Schwarz inequality.** For a width $`h`$, cut a random window $`w`$ into cells $`c_d(z)=\int_{dh}^{(d+1)h}w(x-z)\,dx`$. A $`\gamma`$-Golomb ruler has $`\int(\sum_{a\in A}c_a)^2\le(k-\gamma)h^2\|w\|_2^2+\gamma h`$, because each nonzero difference occurs at most $`\gamma`$ times. If a random table $`T`$ has $`\mathbb E[(w*T)(x)]\ge m(a)`$ on the cell of each $`a`$, Cauchy–Schwarz gives $`h(\sum m(a))^2\le((k-\gamma)h\beta+\gamma)\,\mathbb E\|T\|_2^2`$.
- **A table for two intervals.** If the ruler lies in $`[0,N_1)\cup[N_2,N)`$, take a table for each interval and their maximum; its square is at most the sum of the squares, so the cost is the total length plus one excess $`\alpha+\upsilon`$. Applied with the largest gap as the hole between the two intervals and $`h=\gamma\mu/(\beta k^{3/2})`$, $`\mu=\sqrt{\beta(\alpha+\upsilon)}`$, this gives Theorem 1.
- **A lifted table for the distribution.** Raising the table by a factor $`1+\theta`$ to the left of $`a_\ell`$ weights the first $`\ell`$ elements more; optimizing $`\theta`$ bounds the deficit $`\frac{\ell}{k}a_k-a_\ell`$, and the same for the reflected ruler $`a_k-A`$ bounds the excess: Theorem 2.

The whole proof applies the Cauchy–Schwarz inequality once, with one random table for the union of two intervals.

## Formal verification

Lean proves both theorems as stated, with the random pair of a strong WT-triple given by jointly measurable functions on an arbitrary probability space (a finite list with probabilities, as in the source, is a special case), the integrals as lower Lebesgue integrals and the elements of the ruler indexed from $`0`$. It also proves every lemma: the cells and the basic inequality, the tables, the lifted table, the cut and two-interval inequalities and the deficit bound, and that $`(1,1,1)`$ is a strong WT-triple. Outside Lean, cited from the literature: the constants of the source, its best triple with $`2\sqrt{\alpha\beta}<1.88607`$ and its diameter bound, and Cilleruelo's and Riblet's earlier bounds for Sidon sets. Cited, not read: Cilleruelo's Corollary 6 and the uniform distribution result of Erdős and Freud, as reported by Carter, O'Bryant and Tao. Reading of the source: that the theorems are Conjecture 4.1 for a fixed triple, in the form of Theorems 2.4 and 2.5. Argued in the note: that for $`b\ge1.88607`$ the hypothesis fails for large $`k`$, by the diameter bound of the source with its best triple, and the gap bound for Sidon sets with error $`O(k)`$ from Riblet's work.

[The largest gap](lean/GolombRuler/Main.lean#L398 "GolombRuler.main_gap") · [Uniform distribution](lean/GolombRuler/Main.lean#L361 "GolombRuler.main_distribution") · [The basic inequality](lean/GolombRuler/Kernel.lean#L245 "GolombRuler.basic") · [Two intervals, one table](lean/GolombRuler/Finite.lean#L67 "GolombRuler.two_tables")

[Guide](GUIDE.pdf) · [Research note](golomb-ruler-distribution.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `GolombRuler`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
