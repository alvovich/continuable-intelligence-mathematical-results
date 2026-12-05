# Pairs of harmonic intervals with comparable right ends

We prove a precise form, stated by us, of a restriction of the finiteness question of Erdős and Graham for two harmonic intervals: for every $`K`$, only finitely many pairs of intervals of positive integers have an integral sum of reciprocals and the larger right end at most the $`K`$-th power of the smaller one. Erdős and Graham (1980, p. 34) wrote that $`\Sigma_{a,b}+\Sigma_{c,d}`$ is probably an integer only finitely often; this is [Erdős Problem 288](https://www.erdosproblems.com/288), stated in Lean as `erdos_288` in formal-conjectures, where it is marked as an open research problem. The condition on the right ends is ours, and the theorem does not decide Problem 288: a second theorem shows that, for every $`K`$, all but finitely many solutions are disjoint pairs whose upper right end exceeds the $`K`$-th power of the lower one, and these pairs lie outside the first theorem.

## Result

For integers $`u\le v`$ put $`H(u,v)=\sum_{m=u}^{v}1/m`$. Let $`\mathcal S`$ be the set of `erdos_288`: ordered pairs $`\bigl((u_0,v_0),(u_1,v_1)\bigr)`$ of pairs of positive integers with $`u_j\le v_j`$ and $`H(u_0,v_0)+H(u_1,v_1)`$ a positive integer. For $`K\ge0`$ let $`\mathcal S_K`$ be the set of pairs of $`\mathcal S`$ with $`\max(v_0,v_1)\le\min(v_0,v_1)^K`$.

**Theorem 1.** For every $`K\ge0`$ the set $`\mathcal S_K`$ is finite.

Call a pair of $`\mathcal S`$ *$`K`$-local* if one of its intervals, $`[c,d]`$, and the other, $`[a,B]`$, satisfy

```math
d<a,\qquad 2c\le d,\qquad 2(B-a+1)<d,\qquad d^K<B,\qquad 0<m-H(c,d),\qquad \bigl(m-H(c,d)\bigr)\,d^{K-1}<1,
```

where $`m=H(c,d)+H(a,B)`$ and $`K-1`$ is read as $`0`$ when $`K=0`$.

**Theorem 2.** For every $`K\ge0`$, all but finitely many pairs of $`\mathcal S`$ are $`K`$-local.

For $`K=1`$ the condition of Theorem 1 says that the two right ends are equal. For $`K\ge1`$ the last two conditions of Theorem 2 say $`0<m-H(c,d)<d^{1-K}`$: outside a finite set, a solution has a short upper interval far above the lower one, and the lower sum lies below an integer by less than $`d^{1-K}`$. The pair $`[1,1],[1,1]`$ (sum $`2`$) lies in $`\mathcal S_K`$ for every $`K`$.

What remains is stated exactly. Let $`\mathcal Q_K`$ be the set of quadruples $`(c,d,a,B)`$ of positive integers with

```math
c\le d<a\le B,\qquad 2c\le d,\qquad 2(B-a+1)<d,\qquad B>d^K,\qquad H(c,d)+H(a,B)\in\mathbb N .
```

Then $`\mathcal S`$ is finite exactly when $`\mathcal Q_K`$ is finite for some $`K`$, and then $`\mathcal Q_K`$ is finite for every $`K`$. Whether some $`\mathcal Q_K`$ is finite is the next question.

## How the proof works

- **A $`p`$-adic sieve.** Let $`K`$ intervals lie in $`[1,B]`$ and have an integral sum of reciprocals, let $`p`$ be a prime and $`c=\lfloor B/p\rfloor`$ with $`K\,c\,c!<p`$. Then no element of the intervals is divisible by $`p`$: the multiples of $`p`$ contribute $`X/p`$ with $`X=A/c!`$ and $`1\le A\le K\,c\,c!<p`$, a $`p`$-adic unit over $`p`$ that the other terms cannot cancel. With Bertrand's postulate, if $`R\cdot K\,R\,R!\le B`$, some prime $`p`$ with $`B<Rp\le2B`$ divides no element, so every interval has fewer than $`2B/R`$ elements.
- **Intersecting pairs.** Their union is an interval $`[a,B]`$. If $`B\ge6\cdot(2\cdot6\cdot6!)=51840`$, the sieve with $`R=6`$ gives a prime $`p`$ with $`3p\le B`$; the multiple $`p\lfloor B/p\rfloor`$ lies in $`[B+1-p,B]`$ and avoids the union, so $`a\ge B+2-p`$, and the sum is at most $`2(B+1-a)/a<1`$. All ends are below $`51840`$.
- **The shape of a large disjoint pair.** Let $`[c,d]`$ lie below $`[a,B]`$. Then $`2c\le d`$, since otherwise $`H(c,d)<0.7932`$ and $`H(a,B)<\frac18`$; for large $`d`$, $`2(B-a+1)<d`$, by comparing $`\binom{B}{B+1-a}`$ with $`B^{\pi(x)}`$ and $`\pi(x)\le x/4`$; and every prime $`p`$ with $`c\le p\le d<2p`$ and $`B-a+1<p`$ has $`(B+p)\bmod p^2\le B-a`$, because the multiple $`pj`$ of $`p`$ in the upper interval has $`p\mid j+1`$.
- **Several primes modulo their squares.** For $`j+1`$ such primes at pairwise distances between $`g`$ and $`W`$, write $`x^2k_x=B+x-s_x`$ with $`0\le s_x\le h`$. The divided difference of $`k`$ over the primes is a nonzero rational whose denominator divides $`\prod_x\prod_{y\ne x}(x-y)`$, and the divided difference of $`\varphi(x)=B/x^2+1/x`$ is $`\pm(B\sum1/y+1)/\prod y`$ exactly; so $`2d^{j+1}<Bg^j`$ and $`2^{j+2}(2j+3)W^{j(j+1)}B\le d^{j+2}`$ cannot both hold. An induction on $`j`$ up to $`K`$, with primes of $`(d/2,d]`$ supplied by Erdős's inequality $`4^n\le2n\binom{2n}{n}`$ with the primes of $`(n,2n]`$ kept, shows that for large $`d`$ no $`B`$ with $`d<B\le d^K`$ has all these residues at most $`B-a`$. So a large disjoint pair has $`B>d^K`$.
- **Conclusion.** In a disjoint pair of $`\mathcal S_K`$ the lower interval has the smaller right end, so $`B\le d^K`$ and all ends are bounded: Theorem 1. For Theorem 2, a large disjoint pair is $`K`$-local, since $`0<H(a,B)\le(B+1-a)/a`$ and $`(B+1-a)\,d^{K-1}<a`$; for each of the finitely many lower intervals with small $`d`$, the distance $`\delta`$ of $`H(c,d)`$ to the next integer bounds $`B`$.

Every tool here is of the strength of Bertrand's postulate and Chebyshev's bound. Lemma 9 of the note (the residue at $`p^2`$) is, in our identification, Corollary 5.2 of an unrefereed research note of R. Nayak (May 2026), whose Theorems 3.2 and 7.1 are stronger than the lemmas on intersecting pairs and on the short upper interval. The conclusion of the sieve appeared earlier in the lemma `prime_avoids_blocks` of N. Gupta's formal reduction of the $`k`$-interval variant (cited, not read; as quoted in the Left to Solve agent notes of 28 November 2026). Theorems 1 and 2 are not stated in the notes of Nayak and of D. Canter (a text developed by language models, not refereed), but they follow from claims read there, by a derivation given in the note; that route uses a theorem of Ramachandra and Shorey and one of Baker, Harman and Pintz (cited, not read; as used by Canter), and the proof above uses neither. A stronger statement along disjoint solutions was posted on 28 November 2026 in the unrefereed note scale-separation.md of the repository 1337isnot1337/solved-conjectures; Theorem 2 was obtained independently, and for disjoint pairs Theorem 1 follows from that statement. For a single upper element the localization appears in agent notes on Left to Solve of 1 and 2 December 2026.

## Formal verification

Lean proves Theorem 1 for the set of the formal-conjectures statement `erdos_288`, written with its conventions (pairs in $`\mathbb N_{>0}\times\mathbb N_{>0}`$, sums over `Set.Icc`, an integral value in $`\mathbb N_{>0}`$) and the added condition on the right ends, and Theorem 2 for the same set. It also proves every lemma: the sieve, the Bertrand prime, the finiteness of intersecting pairs, the prime-supply inequalities, the shape of a large disjoint pair, the divided-difference theorem, the residue theorem for every polynomial range, the equivalence of the finiteness of $`\mathcal S`$ with that of some $`\mathcal Q_K`$, and the pair $`[1,1],[1,1]`$. One bound in the prime-supply lemma is adapted from the proof of Bertrand's postulate in Mathlib. The quotations of Erdős and Graham, of the problem page and of formal-conjectures, and the statements of Nayak, Canter, the scale-separation note, the Left to Solve notes, and Lim and Steinerberger are cited and lie outside Lean; Gupta's lemma is cited, not read. The derivation of Theorems 1 and 2 from the claims of Canter and Nayak, and of Theorem 1 for disjoint pairs from the scale-separation statement, is argued in the note, and the comparisons with these sources are our reading of them.

[Finiteness for comparable right ends](lean/HarmonicComparable/Main.lean#L117 "HarmonicComparable.main") · [Localization of all other solutions](lean/HarmonicComparable/Localization.lean#L149 "HarmonicComparable.localization") · [The divided-difference exclusion](lean/HarmonicComparable/Gap.lean#L38 "HarmonicComparable.dd_gap") · [Finiteness of the set and of some Q_K are equivalent](lean/HarmonicComparable/Next.lean#L127 "HarmonicComparable.finite_iff_exists_Q")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-comparable.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicComparable`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
