# An explicit bound for consecutive equal totients in terms of their prime factors

We prove, in a precise form stated by us, an explicit bound for the solutions of $`\varphi(n)=\varphi(n+1)`$: every solution satisfies $`m\,n\le(4m)^{2^{m-1}}`$, where $`m=\omega(n)+\omega(n+1)`$ is the number of distinct prime factors of $`n(n+1)`$. [Erdős Problem 1003](https://www.erdosproblems.com/1003) asks: "Are there infinitely many solutions to $`\phi(n)=\phi(n+1)`$, where $`\phi`$ is the Euler totient function?"; it is stated in Lean as `erdos_1003` in formal-conjectures, where it is marked as an open research problem, and our bound does not decide it: Problem 1003 remains open. The finiteness of the solutions for every fixed bound on $`\omega`$, and with it the equivalence of Problem 1003 with the unboundedness of $`\omega(n)+\omega(n+1)`$ on the solutions, is in substance, in our reading, Theorem 4 of the [Erdős Problem a Day report on Problem 1003](https://erdosproblemaday.com/report/1003) (dated 28 July 2026, not refereed), which bounds $`\max(\omega(n),\omega(n+1))`$ and calls its own proof "qualitative and ineffective"; the bound here is explicit.

## Result

Let $`\varphi`$ be Euler's function and $`\omega(n)`$ the number of distinct prime factors of $`n`$. For $`c\ge0`$ let $`g_c(0)=2`$ and $`g_c(j+1)=c\,g_c(j)^2`$.

**Theorem 1.** Every natural number $`n`$ with $`\varphi(n)=\varphi(n+1)`$ satisfies

```math
m\,n\le(4m)^{2^{m-1}},\qquad m=\omega(n)+\omega(n+1).
```

**Theorem 2.** Let $`n\ge1`$, $`\varphi(n)=\varphi(n+1)`$, $`m=\omega(n)+\omega(n+1)`$ and $`c\ge2m`$. Then $`n\le2\,g_c(m-1)`$.

**Corollary 3.** For every $`M`$, every solution $`n`$ of $`\varphi(n)=\varphi(n+1)`$ with $`\omega(n)+\omega(n+1)\le M`$ satisfies $`n\le2\,g_{2M}(M-1)`$. In particular these solutions form a finite set.

**Corollary 4.** The set of solutions of $`\varphi(n)=\varphi(n+1)`$ is finite if and only if $`\omega(n)+\omega(n+1)`$ is bounded on it. Equivalently, `erdos_1003` holds if and only if for every $`M`$ there is a solution $`n`$ with $`\omega(n)+\omega(n+1)>M`$.

Theorem 1 is the case $`c=2m`$ of Theorem 2, since $`c\,g_c(j)=(2c)^{2^j}`$. "Explicit" means that the right side is a closed expression in $`m`$ alone: for the solutions $`n=1,3,15`$, with $`m=1,2,3`$, Theorem 1 reads $`1\le4`$, $`6\le64`$ and $`45\le12^4`$. The number $`0`$ is not a solution, as $`\varphi(0)=0\ne1=\varphi(1)`$. The bound says nothing about the existence of solutions with large $`m`$; by Corollary 4 the whole of Problem 1003 lies there.

In the other direction, slides of P. Kinlaw on joint work with J. Bayless state lower bounds for $`\omega`$ on the solutions in residue classes, for example $`\omega(n)\ge33`$ for a solution $`n>1`$ with $`n\equiv5\pmod 6`$. T. Tao wrote in a forum comment of 30 October 2025, without a proof, that for a solution the two products $`\prod_{p\mid n}\frac{p-1}{p}`$ and $`\prod_{p\mid n+1}\frac{p-1}{p}`$ have to be very close but not equal, and that "this forces larger and larger numbers of factors to show up for at least one of these products as $`n`$ increases"; what Theorems 1 and 2 add is an explicit bound for $`n`$ in terms of $`m`$. The problem page records the bound $`x/\exp((\log x)^{1/3})`$ of Erdős, Pomerance and Sárközy for the number of solutions $`n\le x`$ (cited, not read; as recorded on that page). A route through a hypothesis on pairs of primes, the construction of Graham, Holt and Pomerance (cited, not read; as stated in Lemma 1 of [Ford](https://arxiv.org/abs/2002.12155)), needs a number $`j`$ such that $`j`$ and $`j+k`$ have the same prime factors, and Ford notes that "for odd $`k`$ there are no such numbers $`j`$"; so, by our inference, it gives nothing for the shift $`k=1`$.

## How the proof works

- **Two prime sets.** Let $`P`$ and $`Q`$ be the sets of primes dividing $`n\ge1`$ and $`n+1`$. They are disjoint, so $`S=P\cup Q`$ has $`m`$ elements, and $`2\in S`$ because one of $`n`$, $`n+1`$ is even. For a set $`T`$ of primes write $`R(T)=\prod_{p\in T}(1-1/p)`$; then $`\varphi(n)=n\,R(P)`$ and $`\varphi(n+1)=(n+1)R(Q)`$.
- **A nonzero integer (Lemma 5).** If $`u,v\ge1`$ are coprime and $`v\,\varphi(u)=u\,\varphi(v)`$, then $`u=v=1`$: $`u`$ divides $`v\,\varphi(u)`$ and is prime to $`v`$, so $`u\mid\varphi(u)`$, while $`\varphi(u)<u`$ for $`u>1`$; symmetrically for $`v`$.
- **The gap (Lemma 7).** Let $`c\ge2m`$ and $`A\subseteq S`$ with $`\Pi=\prod_{p\in A}p\ge2`$, and suppose every prime of $`S\setminus A`$ exceeds $`c\,\Pi`$. Put $`a=\prod_{P\cap A}p`$, $`b=\prod_{Q\cap A}p`$, $`\alpha=R(P\cap A)`$, $`\beta=R(Q\cap A)`$, $`\tau=R(P\setminus A)`$, $`\sigma=R(Q\setminus A)`$. The equation reads $`n\,\alpha\tau=(n+1)\beta\sigma`$, so $`E=\alpha\tau-\beta\sigma`$ satisfies $`nE=\beta\sigma\in[0,1]`$. The integer $`D=b\,\varphi(a)-a\,\varphi(b)=\Pi(\alpha-\beta)`$ is nonzero by Lemma 5. Since $`1-\prod(1-x_i)\le\sum x_i`$ for $`x_i\in[0,1]`$ (Lemma 6) and $`S\setminus A`$ has at most $`m`$ primes, each above $`c\,\Pi`$, $`(1-\tau)+(1-\sigma)\le m/(c\Pi)\le1/(2\Pi)`$, so $`\Pi\,|E-(\alpha-\beta)|\le\frac12`$. As $`E\ge0`$, $`D\le-1`$ is impossible; so $`D\ge1`$, $`\Pi E\ge\frac12`$, and $`\frac n2\le n\,\Pi E=\Pi\beta\sigma\le\Pi`$, that is $`n\le2\Pi`$.
- **A greedy chain (Lemma 8).** Start with $`A=\{2\}`$. While some prime $`s`$ of $`S\setminus A`$ satisfies $`s\le c\prod_A q`$, add it; the new product is at most $`c\bigl(\prod_A q\bigr)^2`$, so after $`j`$ additions it is at most $`g_c(j)`$. After at most $`m-1`$ additions either every remaining prime exceeds $`c\prod_A q`$ or $`A=S`$, and Lemma 7 applies with $`\Pi\le g_c(m-1)`$: Theorem 2.
- **Closed form (Lemma 9).** $`c\,g_c(j+1)=\bigl(c\,g_c(j)\bigr)^2`$ gives $`c\,g_c(j)=(2c)^{2^j}`$, and with $`c=2m`$ Theorem 2 becomes $`m\,n\le2m\,g_{2m}(m-1)=(4m)^{2^{m-1}}`$.
- **Corollaries.** For Corollary 3 take $`c=2M`$ and use that $`g_{2M}`$ is nondecreasing; for Corollary 4, a finite set of solutions has a largest value of $`\omega(n)+\omega(n+1)`$, and conversely a bound $`M`$ puts every solution below $`2\,g_{2M}(M-1)`$.

For example $`n=15`$: $`\varphi(15)=\varphi(16)=8`$, $`P=\{3,5\}`$, $`Q=\{2\}`$, $`m=3`$, $`c=6`$. The chain passes from $`\{2\}`$ (product $`2`$, and $`3\le c\cdot2=12`$) to $`\{2,3\}`$ (we add $`3`$; $`5`$ would serve as well; product $`6\le g_6(1)=24`$, and $`5\le36`$) to $`S`$ (product $`30\le g_6(2)=3456`$). In Lemma 7 with $`A=S`$: $`a=15`$, $`b=2`$, $`D=2\cdot8-15\cdot1=1`$, $`\alpha-\beta=\frac8{15}-\frac12=\frac1{30}`$, and $`n=15\le2\cdot30=60`$, while Theorem 2 gives $`n\le2\,g_6(2)=6912`$ and Theorem 1 gives $`45\le12^4=20736`$.

## Formal verification

Lean proves Theorem 1 as stated, with $`\varphi`$ as `Nat.totient` and $`\omega`$ as the number of distinct prime factors, for every natural number $`n`$ (the case $`n=0`$ included), and every other numbered statement of the note: Theorem 2, both sentences of Corollary 3, Corollary 4 together with its form for `erdos_1003`, whose text is copied from formal-conjectures (Apache-2.0), and Lemmas 5 to 9, with Lemma 6 over any linearly ordered field; it also proves the facts on the two prime sets. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The question of the problem page, the statement `erdos_1003`, Theorem 4 of the Erdős Problem a Day report and its words, Tao's comment, Ford's sentences and Kinlaw's slides are cited and lie outside Lean; the bound of Erdős, Pomerance and Sárközy and the construction of Graham, Holt and Pomerance are cited, not read, through the problem page and through Ford. The comparison of Corollaries 3 and 4 with Theorem 4 of the report, and of Lemma 5 with Ford's sentence on equal ratios $`\varphi(a)/a=\varphi(b)/b`$, is our reading of these sources; that the construction of Graham, Holt and Pomerance gives nothing for $`k=1`$ is argued in the note.

[The explicit bound](lean/TotientOmega/Main.lean#L455 "TotientOmega.main") · [The bound with a free constant c](lean/TotientOmega/Main.lean#L366 "TotientOmega.omega_bound_general") · [The explicit bound for bounded ω](lean/TotientOmega/Main.lean#L410 "TotientOmega.bounded_omega_le") · [Problem 1003 is equivalent to unbounded ω](lean/TotientOmega/Main.lean#L472 "TotientOmega.erdos1003_iff_omegaUnbounded")

[Guide](GUIDE.pdf) · [Research note](totient-pair-omega.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TotientOmega`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
