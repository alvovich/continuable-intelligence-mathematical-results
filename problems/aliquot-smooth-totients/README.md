# Sums of proper divisors that are smooth totients

We prove a precise form, stated by us, of a density bound for the sum-of-proper-divisors function $`s(n)=\sigma(n)-n`$ on a special set of values: if $`\mathcal A_\eta`$ is the set of the values $`\varphi(M)`$ for which every prime factor of $`M`$ is at most $`\varphi(M)^\eta`$, then the upper density of $`\{n: s(n)\in\mathcal A_\eta\}`$ tends to $`0`$ as $`\eta\to0`$. The problem comes from a list of open problems drawn from the research literature: Erdős, Granville, Pomerance and Spiro conjectured that $`s^{-1}(\mathcal A)`$ has density $`0`$ whenever $`\mathcal A`$ has density $`0`$ (their paper cited, not read; as stated in Conjecture 1.1 of Pollack, Pomerance and Thompson, "Divisor-sum fibers"; [Erdős Problem 955](https://www.erdosproblems.com/955)); our theorem concerns only the sets $`\mathcal A_\eta`$ and does not decide that conjecture. The statement also follows from Theorem 1.2 of [Pollack, Pomerance and Thompson](https://arxiv.org/abs/1706.03120v1) together with lemmas of this note, by a derivation of ours outside Lean; the proof given here is elementary, uses no sieve bounds, and is checked in Lean.

## Result

Let $`P(n)`$ be the largest prime factor of $`n\ge2`$, $`\omega_1(m)`$ the number of primes $`p`$ with $`p\,\|\,m`$, and $`\omega_{\mathrm{odd}}(M)`$ the number of odd primes dividing $`M`$.

**Theorem 1.** For every $`\kappa>0`$ there is $`\eta>0`$ such that for all large $`N`$

```math
\#\{0\le n<N:\ s(n)\in\mathcal A_\eta\}\le\kappa N .
```

So the upper density of $`s^{-1}(\mathcal A_\eta)`$ is at most $`\kappa`$ for $`\eta\le\eta(\kappa)`$; density $`0`$ for a fixed $`\eta`$ is the next question.

## How the proof works

- **Parity of $`\sigma`$ and $`\varphi`$.** For odd $`m`$, $`2^{\omega_1(m)}\mid\sigma(m)`$, and $`2^{\omega_{\mathrm{odd}}(M)}\mid\varphi(M)`$. If $`2^{j+1}\mid\sigma(m)`$, then $`s(2^jm)\equiv2^jm\pmod{2^{j+1}}`$, so $`s(2^jm)=\varphi(M)`$ forces $`\omega_{\mathrm{odd}}(M)\le j`$: the totient $`M`$ has few odd prime factors.
- **Few odd primes to the first power is rare.** By the Chinese remainder theorem the integers with $`p\,\|\,x`$ for no $`p`$ in a finite set $`B`$ have density $`\prod_{p\in B}(1-(p-1)/p^2)\le\exp(-\sum_{p\in B}1/(2p))`$; divergence of $`\sum1/p`$ makes $`\omega_1(m)\le j`$ rare.
- **Discarding exceptional $`n`$.** Integers divisible by $`2^J`$, integers whose prime factors are all at most $`N^\delta`$ (counted with Chebyshev's bound $`\prod_{p\le y}p\le4^y`$ and Legendre's formula), integers with a large square factor, those with few simple odd primes, and primes are each at most a small multiple of $`N`$.
- **A fibre count for the rest.** For the remaining $`n`$ the largest prime $`q=P(n)>N^\delta`$ divides $`n`$ once, and $`s(n)=q\,s(n/q)+\sigma(n/q)`$, so the pair $`(n/q,s(n))`$ determines $`n`$. The values $`s(n)=\varphi(M)`$ come from $`M\le2^JN^2`$ with fewer than $`J`$ odd prime factors, all at most $`N^{2\eta}`$, and there are only $`N^{O(\eta J)}`$ of those; so the rest number at most $`N^{1-\delta/2}`$ up to constants.

For example $`m=15`$ has $`\omega_1(15)=2`$ and $`\sigma(15)=24`$, divisible by $`4`$; then $`s(30)=42\equiv2\pmod4`$, so any $`M`$ with $`\varphi(M)=42`$, such as $`43`$, $`49`$, $`86`$ or $`98`$, has at most one odd prime factor.

## Formal verification

Lean proves Theorem 1 with $`s`$ as the sum over proper divisors and $`\mathcal A_\eta`$ as the set of totients $`\varphi(M)`$, $`M>0`$, whose prime factors are at most $`\varphi(M)^\eta`$ as real numbers; the count over $`[0,N)`$ includes $`n=0`$. It also proves every lemma: the arithmetic of $`\sigma`$, $`\varphi`$ and $`s`$, the bound for smooth numbers, the bound for primes, the density of integers with few simple primes, and the count of totients with few odd prime factors, as well as the fact that $`2^{j+1}\mid\sigma(m)`$ for odd $`m`$ outside a set of density $`0`$. The theorem of Pollack, Pomerance and Thompson and the lemma of Pollack and Pomerance on divisibility of $`\sigma(n)`$ are cited; the conjecture of Erdős, Granville, Pomerance and Spiro is cited, not read, as stated by Pollack, Pomerance and Thompson; our description of the proof as the easy range of their fibre argument is a reading of their paper; the derivation of Theorem 1 from the theorem of Pollack, Pomerance and Thompson is ours and lies outside Lean.

[Small upper density for smooth totient values](lean/AliquotSmooth/Main.lean#L311 "AliquotSmooth.main") · [The parity constraint](lean/AliquotSmooth/Arith.lean#L73 "AliquotSmooth.not_dvd_aliquot") · [Few simple primes are rare](lean/AliquotSmooth/Density.lean#L128 "AliquotSmooth.density_few_simple") · [Counting totients with few odd primes](lean/AliquotSmooth/MCount.lean#L60 "AliquotSmooth.card_built_le")

[Guide](GUIDE.pdf) · [Research note](aliquot-smooth-totients.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `AliquotSmooth`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
