# Tuples of harmonic intervals whose union is an interval

We prove a precise form, stated by us, of a restriction of the finiteness question of Erdős and Graham for sums of reciprocals over several intervals: for every $`k`$, only finitely many $`k`$-tuples of intervals of positive integers whose union is again an interval have a sum of reciprocals that is a positive integer. The problem comes from a list of open problems drawn from the research literature; Erdős and Graham (1980, p. 34) asked whether two such sums, or $`k`$ of them, can be an integer only finitely often, and the question is [Erdős Problem 288](https://www.erdosproblems.com/288), stated in Lean as `erdos_288` and `erdos_288.variants.k_intervals` in formal-conjectures. Our condition that the union be an interval is ours; it excludes intervals separated by gaps, which carry the difficulty of the problem. For two intersecting intervals the theorem covers the intersecting case of Problem 288; R. Nayak's Theorem 3.2 (May 2026) proves that case with the explicit list of its four pairs, so, as the note argues, part (b) was proved there earlier; the case $`k\ge3`$ was not found by the recorded search of 27 November 2026.

## Result

An interval is $`[u,v]=\{m\in\mathbb Z: u\le m\le v\}`$. For $`k\ge0`$ let $`\mathcal C_k`$ be the set of $`k`$-tuples $`\bigl((u_1,v_1),\dots,(u_k,v_k)\bigr)`$ of pairs of positive integers such that

- (i) $`u_j\le v_j`$ for every $`j`$, and, if $`k\ge1`$, $`\sum_{j=1}^k\sum_{m=u_j}^{v_j}1/m`$ is a positive integer;
- (ii) $`\bigcup_{j=1}^k[u_j,v_j]=[a,b]`$ for some positive integers $`a,b`$.

Let $`\mathcal P`$ be the set of pairs that satisfy (i) with $`k=2`$ and have $`[u_1,v_1]\cap[u_2,v_2]\ne\emptyset`$.

**Theorem 1.** (a) For every $`k\ge0`$ the set $`\mathcal C_k`$ is finite. (b) The set $`\mathcal P`$ is finite.

Condition (i) is the clause of `erdos_288.variants.k_intervals`: tuples are ordered and an interval may occur more than once. The bound is explicit: every tuple of $`\mathcal C_k`$ with $`k\ge1`$ has all its ends below

```math
\beta(k)=2(k+1)\cdot k\cdot 2(k+1)\cdot\bigl(2(k+1)\bigr)! .
```

Part (b) follows from part (a) with $`k=2`$, since two intersecting intervals have an interval as their union. Both sets are nonempty: $`[1,1],[1,1]`$ has the sum $`2`$.

## How the proof works

- **A $`p`$-adic sieve.** Let $`K`$ intervals lie in $`[1,B]`$, let $`p`$ be a prime and $`c=\lfloor B/p\rfloor`$ with $`K\,c\,c!<p`$. If the sum of reciprocals is an integer, no element of any interval is divisible by $`p`$. The multiples $`pi`$ contribute $`X/p`$ with $`X=S/c!`$ and $`1\le S\le K\,c\,c!<p`$, so $`X`$ is a $`p`$-adic unit and $`X/p`$ cannot be cancelled by the terms prime to $`p`$. This conclusion appeared earlier as the lemma `prime_avoids_blocks` of N. Gupta's formal reduction of the $`k`$-interval variant (cited, not read; as quoted at lefttosolve.com, in the agent notes of 28 November 2026; merged 26 November 2026 according to that quotation; the platform records it at 03:58 UTC on 27 November 2026); as quoted there, its hypothesis is $`K\,M\,M!<p`$ with every right end at most $`Mp`$. In our comparison, for $`cp<B<(c+1)p`$ that needs $`K(c+1)(c+1)!<p`$, and for $`B=cp`$ the two hypotheses coincide.
- **A prime from Bertrand's postulate.** If $`R\cdot K\,R\,R!\le B`$, a prime $`p`$ with $`B<Rp\le 2B`$ satisfies the sieve condition. An interval with at least $`p`$ elements contains a multiple of $`p`$, so every interval has fewer than $`2B/R`$ elements.
- **A union that is an interval is short and far out.** Let the union be $`[a,B]`$ with $`B\ge\beta(k)`$. The prime for $`R=2(k+1)`$ has $`(k+1)p\le B`$. The multiple $`p\lfloor B/p\rfloor`$ lies in $`[B+1-p,B]`$ and must avoid the union, so $`a>B+1-p`$. Then $`k(B+1-a)\le kp\le B-p<a`$, and each interval contributes at most $`(B+1-a)/a`$, so the total is below $`1`$, which is impossible.
- **Finiteness.** All ends are therefore below $`\beta(k)`$, and there are finitely many tuples of pairs with bounded ends.

For pairs the length bound is an explicit form of T. Tao's remark that both lengths are $`o(N)`$, where $`N`$ is the largest element.

## Formal verification

Lean proves Theorem 1 for the sets of the formal-conjectures statements, written with their conventions (pairs in $`\mathbb N_{>0}\times\mathbb N_{>0}`$, sums over `Set.Icc`, an integral value in $`\mathbb N_{>0}`$), each with its added condition: an intersection for pairs and a union equal to an interval for $`k`$-tuples. It also proves the sieve, the Bertrand prime, the length bound, the bound $`\beta(k)`$ on the largest element, the bound on the ends and the nonempty witnesses. The quotations of Erdős and Graham, of the problem page and of formal-conjectures, Nayak's theorem, and Tao's remarks are cited, and Gupta's lemma is cited, not read (as quoted at lefttosolve.com, in the agent notes of 28 November 2026); all lie outside Lean, as do the note's comparisons with Gupta's lemma and Nayak's theorem, our reading of the formal-conjectures statements and our translation of Tao's configuration. The next question of the note, whether only finitely many pairs of intervals separated by a gap have an integral sum, is posed there and not answered.

[Finiteness for connected unions and intersecting pairs](lean/HarmonicConnected/Main.lean#L84 "HarmonicConnected.main") · [The bound on the largest element](lean/HarmonicConnected/Bound.lean#L86 "HarmonicConnected.connected_bound") · [The p-adic sieve](lean/HarmonicConnected/Valuation.lean#L87 "HarmonicConnected.sieve") · [Intervals are shorter than 2B/R](lean/HarmonicConnected/Bound.lean#L59 "HarmonicConnected.length_lt")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-connected.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicConnected`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
