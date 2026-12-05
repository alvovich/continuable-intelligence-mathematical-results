# Coprime mappings between long intervals on Gaussian lines

We prove the conjecture of Carlos, Iwanojko, Keller and Robertson exactly as they posed it for the Gaussian lines of their Section 4: on every primitive Gaussian line other than the real and the imaginary line there is a bound $`B_L`$ such that for every $`n>B_L`$ any $`n`$ consecutive points of the line can be mapped bijectively onto the next $`n`$ points so that each point is coprime to its image in $`\mathbb Z[i]`$. On all other Gaussian lines no such bound exists, so both restrictions of their Section 4 are necessary. [Source paper, abstract, introduction and §4](https://doi.org/10.5281/zenodo.8349070)

## Result

Let $`\alpha_0=a+bi`$ and $`\delta=c+di`$ be Gaussian integers with $`\gcd(c,d)=1`$, and let $`\alpha_k=\alpha_0+\delta k`$ for $`k\in\mathbb Z`$; these are the Gaussian integers of a line $`L`$. The line is primitive if $`\alpha_0`$ and $`\delta`$ are coprime in $`\mathbb Z[i]`$, and $`\Delta=ad-bc`$ is its determinant. A coprime mapping is a bijection $`f`$ with $`\alpha`$ and $`f(\alpha)`$ coprime in $`\mathbb Z[i]`$ for every $`\alpha`$.

**Theorem 1.** Let $`L`$ be a primitive Gaussian line with $`\Delta\ne0`$. There is $`B`$ such that for all $`n>B`$ and all $`k\in\mathbb Z`$ there is a coprime mapping

```math
\{\alpha_k,\dots,\alpha_{k+n-1}\}\to\{\alpha_{k+n},\dots,\alpha_{k+2n-1}\}.
```

**Proposition 2.** If $`\alpha_0`$ and $`\delta`$ are not coprime, no coprime mapping between such intervals exists for any $`n\ge1`$ and $`k`$. If $`\alpha_0=0`$, then for every $`n\ge2`$ some $`k`$ has none. A bound $`B`$ as in Theorem 1 exists if and only if $`L`$ is primitive and $`\Delta\ne0`$.

A primitive line has $`\Delta=0`$ exactly when it is, up to indexing, the real or the imaginary line, which is why these two lines are excluded. The bound $`B`$ is uniform in the position $`k`$ of the intervals but is not made explicit. The source proves the conjecture for the primitive lines with $`1+i\mid\delta`$, or with $`3`$, $`7`$ and one of $`11`$, $`19`$ not dividing $`\Delta`$, for all $`n`$ (its Theorem 5), and for the lines without a prime $`p\equiv3\pmod 4`$, $`p\ge100`$, dividing a point of the line, for $`n\ge102`$ (its Theorem 9).

## How the proof works

- **From Gaussian integers to integers.** Let $`Q(k)`$ be the norm of $`\alpha_k`$. If $`\gcd(j-i,Q(i))=1`$, then $`\alpha_i`$ and $`\alpha_j=\alpha_i+\delta(j-i)`$ are coprime. A prime $`p\equiv3\pmod4`$ with $`p\nmid\Delta`$ never divides $`Q(k)`$, and for any odd prime $`p`$ the $`k`$ with $`p\mid Q(k)`$ fill at most one class modulo $`p`$ if $`p\equiv3\pmod 4`$ and at most two if $`p\equiv1\pmod 4`$. So $`\alpha_i,\alpha_j`$ are coprime whenever $`j-i`$ is *inert*: a positive integer all of whose primes are $`3`$ modulo $`4`$ and do not divide $`\Delta`$.
- **Descent from a base interval.** A length $`n`$ is good if every interval of $`n`$ indices has a coprime mapping onto the next one. If $`m\le n`$ is good and $`m+n`$ is inert, then $`n`$ is good: shift the first $`n-m`$ indices by $`m+n`$ and use the mapping for $`m`$ on the rest. Products $`p^xq^y`$ of two inert primes are dense on a logarithmic scale, so all lengths in one interval $`[B,1.02B]`$ being good makes all $`n\ge B`$ good.
- **Matchings by Hall's theorem.** The indices of each interval split into two progressions of opposite parity, and the bipartite graph of coprime pairs between them has a perfect matching as soon as few vertices have small degree. Inclusion and exclusion over small primes and moment bounds over large primes, with at most two marked classes per prime, give that degree condition, following the method of Pomerance after Bohman and Peng.
- **Choosing the scale.** Since $`\sum\Lambda(n)n^{-1-s}`$ over $`n\equiv3\pmod 4`$ is at least $`1/(2s)-C`$, infinitely many intervals $`[\lambda^i,\lambda^{i+1})`$ contain many primes $`p\equiv3\pmod 4`$ not dividing $`\Delta`$. Multiplying them by fixed inert numbers $`M_1\approx0.6R`$ and $`M_2\approx1.05R`$ fills two windows of differences with many inert numbers, and this makes every $`n\in[B,1.02B]`$ good for $`B=\lceil RY\rceil`$ at such a scale $`Y=\lambda^i`$.

For example, on the line $`\alpha_k=(1+k)+2ki`$ ($`\alpha_0=1`$, $`\delta=1+2i`$, $`\Delta=2`$) the number $`7`$ is inert, so the length $`6`$ is good: $`\alpha_j\mapsto\alpha_{j+7}`$ for the first five indices and $`\alpha_{k+5}\mapsto\alpha_{k+6}`$, as consecutive points differ by $`\delta`$ and are coprime on a primitive line.

## Formal verification

Lean proves Theorem 1 with the line given by $`\alpha_0,\delta\in\mathbb Z[i]`$, the hypotheses $`\gcd(c,d)=1`$, $`\alpha_0,\delta`$ coprime and $`\Delta\ne0`$, intervals as images of $`[k,k+n)`$, and coprimality in Mathlib's sense in $`\mathbb Z[i]`$. It also proves Proposition 2 and every lemma of the note: the reduction to integers, the descent, the density of $`p^xq^y`$, the base-interval lemma, the Hall-type matching criterion, the sieve and moment bounds, the window lemma and the choice of scale, the last from Mathlib's lower bound for the $`L`$-series of the von Mangoldt function on a residue class. The conjecture and the Theorems 5 and 9 of the source, its Conjecture 1 on explicit values of $`B_L`$, and the results of Pomerance and Selfridge are cited; our reading of where the source states the conjecture and which lines its sections consider lies outside Lean.

[Long intervals on primitive Gaussian lines with nonzero determinant](lean/GaussianLine/Main.lean#L307 "GaussianLine.main") · [A bound exists exactly for these lines](lean/GaussianLine/Extras.lean#L104 "GaussianLine.bound_iff") · [The descent step](lean/GaussianLine/Descent.lean#L17 "GaussianLine.Good.descent") · [Many inert differences give a good length](lean/GaussianLine/Base.lean#L212 "GaussianLine.good_of_windows")

[Guide](GUIDE.pdf) · [Research note](gaussian-line-coprime-mappings.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `GaussianLine`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
