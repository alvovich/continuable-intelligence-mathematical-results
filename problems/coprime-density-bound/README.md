# An inclusion-exclusion bound for systems of congruences

We settle the case of Problem 4 of Harrington, Klein, Lowrance and Trifonov that concerns the number of prime factors of the moduli: the density of the integers covered by congruences with distinct moduli is at most the inclusion–exclusion sum over coprime pairs and triples of moduli whenever the moduli have at most seven prime factors in all, and this fails for some system whose moduli have the eight prime factors $`2,3,5,\dots,19`$. Their [Theorem 1.9 and Problem 4](https://arxiv.org/abs/2605.18644v1) prove the bound when all moduli are built from $`2,3,5`$ and ask whether this condition is needed and, if so, for less restrictive ones; M. Schroeder showed that some condition is needed, with a system of $`75`$ moduli. Other sets of eight primes, and conditions of other kinds, are the remaining part of the question.

## Result

Let $`M`$ be a finite set of integers $`m\ge2`$, let $`S_k(M)`$ be the sum of $`1/(m_1\cdots m_k)`$ over the sets of $`k`$ pairwise coprime elements of $`M`$, and $`B(M)=S_1(M)-S_2(M)+S_3(M)`$. For a residue class modulo each $`m\in M`$, let $`\delta`$ be the density of the integers in at least one of the classes.

**Theorem 1.** If $`\mathop{\mathrm{lcm}}\nolimits (M)`$ has at most seven prime factors, then $`\delta\le B(M)`$ for every choice of the classes.

**Theorem 2.** There are a set $`M`$ such that the prime factors of $`\mathop{\mathrm{lcm}}\nolimits (M)`$ are $`2,3,5,7,11,13,17,19`$, and classes with $`\delta>B(M)`$.

**Theorem 3.** For every $`c`$ there are a set $`M`$ with $`B(M)<c`$ and classes that cover all integers.

Theorems 1 and 2 show that in a condition on the number of primes, seven is the largest number that works. Theorem 3 concerns the last sentence of Theorem 1.9 of the source, by which a system with $`B(M)<1`$ does not cover the integers; Theorem 1 keeps that sentence true for at most seven primes.

## How the proof works

- **Recurrences.** With $`J_n=\sum_{k\le n}(-1)^kS_k`$ and $`I=\sum_k(-1)^kS_k`$, adding a modulus $`m`$ changes $`J_{n+1}`$, $`I`$ and the uncovered density $`U`$ by $`\frac1m`$ times the same quantity for the moduli coprime to $`m`$ (exactly for $`J`$ and $`I`$, as a lower bound for $`U`$, by the Chinese remainder theorem). Since $`B=1-J_3`$ and $`\delta=1-U`$, Theorem 1 says $`U\ge J_3`$.
- **Shearer's lemma.** In the region where all $`I(G)>0`$, the events "$`x`$ lies in the class of $`m`$" with independence for coprime moduli satisfy $`I\le U`$; sets with $`S_1<1`$ lie in the region, and a block of pairwise non-coprime moduli can be added while $`I`$ stays positive.
- **Outside the region.** If the moduli not divisible by the smallest prime $`p_1`$ leave the region, an explicit estimate of the weights $`\prod_{k\in T}1/(p_k-1)`$ over supports of at most five odd primes, carried out with exact rational constants, shows $`J_3(M)\le0`$, so the bound is trivial. Otherwise Shearer's lemma gives $`U(M)\ge I(M)\ge J_3(M)`$.
- **Eight primes.** Moduli divisible by $`3`$ or $`5`$ built from $`3,5,7,11,13,17`$ have no three pairwise coprime elements and $`J_2\le-0.0255`$; adding the even divisors of $`2^{12}\cdot19`$, coprime to them, gives $`1-B(M)>\frac1{4096}`$, while the classes $`\lfloor m/2\rfloor`$ leave uncovered only multiples of $`2^{12}`$.
- **Coverings with small bound.** The classes $`0\bmod2`$, $`0\bmod3`$, $`1\bmod4`$, $`5\bmod6`$, $`7\bmod12`$ cover all integers with $`B=\frac{13}{12}`$; adding the moduli $`5(6i+1)`$ gives $`B(M)=1+\frac1{12}(1-W)`$ with $`W=\sum_i\frac1{5(6i+1)}\to\infty`$.

## Formal verification

Lean proves the three theorems with the density computed over one period $`\mathop{\mathrm{lcm}}\nolimits (M)`$ and all sums as exact rationals, together with the recurrences, Shearer's lemma, the region lemmas, the weight bounds, the five-prime estimate and the case analysis. The quotations of Harrington, Klein, Lowrance and Trifonov, Schroeder's Proposition 3.7 and Theorem 3.2 are cited, and Shearer's lemma in the form of Scott and Sokal is cited, not read (read as Theorem 3.2 of Schroeder); all lie outside Lean; the Lean proof of Shearer's lemma for this setting is its own.

[The bound for at most seven primes](lean/CoprimeDensity/Seven.lean#L351 "CoprimeDensity.main_seven") · [A counterexample with eight primes](lean/CoprimeDensity/Eight.lean#L473 "CoprimeDensity.main_eight") · [Coverings with arbitrarily small bound](lean/CoprimeDensity/Covering.lean#L129 "CoprimeDensity.main_covering") · [Shearer's inequality](lean/CoprimeDensity/Shearer.lean#L78 "CoprimeDensity.shearer")

[Guide](GUIDE.pdf) · [Research note](coprime-density-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CoprimeDensity`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
