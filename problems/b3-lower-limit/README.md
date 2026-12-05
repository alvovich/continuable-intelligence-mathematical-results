# The lower limit of the counting function of a B3 set

We prove a precise form, stated by us, of an upper bound related to Erdős Problem 41: for every set $`A`$ of natural numbers whose sums of three elements are distinct, the lower limit $`\ell`$ of $`|A\cap[1,N]|/N^{1/3}`$ satisfies $`\ell^3(T^2+\frac12)\le2`$ with $`T=\int_0^1(1-s^3)^{1/3}\,ds`$, and in particular $`\ell\le59/50`$. The problem comes from a list of open problems drawn from the research literature: [Erdős Problem 41](https://www.erdosproblems.com/41) asks whether $`\ell=0`$ for every infinite such set, and it is recorded there as open. Our theorem bounds $`\ell`$ from above by a positive constant and does not decide whether $`\ell=0`$. L. Parobek (November 2026) proved $`\ell\le1.199856`$ by another method; the constant $`(2/(T^2+\frac12))^{1/3}\approx1.1603`$ here is smaller.

## Result

A set $`A\subset\mathbb N`$ is a $`B_3`$ set if $`a+b+c=d+e+f`$ with elements of $`A`$ implies that the multisets $`\{a,b,c\}`$ and $`\{d,e,f\}`$ are equal. Let $`A(N)=|A\cap[1,N]|`$ and

```math
\ell(A)=\liminf_{N\to\infty}\frac{A(N)}{N^{1/3}},\qquad T=\int_0^1(1-s^3)^{1/3}\,ds .
```

The lower limit is finite, since $`A(N)^3\le27(3N+1)`$.

**Theorem 1.** For every $`B_3`$ set $`A`$, $`\ell(A)^3\bigl(T^2+\frac12\bigr)\le2`$.

**Theorem 2.** For every $`B_3`$ set $`A`$, $`\ell(A)\le59/50`$.

Theorem 2 follows from Theorem 1 and $`T\ge107/125`$. Equivalently, $`A(N)<\frac{59}{50}N^{1/3}`$ for infinitely many $`N`$; and if $`A(N)\ge cN^{1/3}`$ for all large $`N`$, then $`c^3(T^2+\frac12)\le2`$. The number $`T`$ is the area under the curve $`s^3+t^3=1`$ in the unit square.

## How the bound arises

- **Sums in windows are rare.** Count the pairs whose sum falls in a window $`(x-H,x]`$: $`W(x)`$ for pairs of elements up to $`N`$ with sum at most $`N`$, and $`V(x)`$ for one element up to $`N`$ and one in $`(N,M]`$. The $`B_3`$ property says that $`a+b-c`$ with $`c\notin\{a,b\}`$ determines $`a,b,c`$ up to order, and this gives $`\sum_x\bigl(W(x)^2+2V(x)^2\bigr)\le2nH^2+2nn'^2H`$ with $`n=A(N)`$, $`n'=A(M)`$.
- **Near pairs are many.** If $`A(k)\ge l\,k^{1/3}`$ for all large $`k`$, then in the scale $`N=m^3q`$ the pairs with $`a+b\le N`$ number at least $`\kappa^2\sigma_m`$, $`\kappa=l\,q^{1/3}`$, where $`\sigma_m=\sum_{i=1}^m(m^3-i^3)^{1/3}`$ is a lower sum for $`m^2T`$. By Cauchy–Schwarz their windows carry $`\sum W(x)^2\ge l^4\sigma_m^2q^{7/3}/(m^3+1)`$ when $`H=q`$.
- **Far pairs add a second term.** A weighted count of the pairs with the second element beyond $`N`$, again with summation by parts and Cauchy–Schwarz, bounds $`\sum V(x)^2`$ from below when $`A(N)`$ is close to its lower limit.
- **Passing to the limit.** Choosing $`N`$ where $`A(N)\le u N^{1/3}`$, letting $`l,u\to\ell`$, then $`K=m^2`$ and $`m\to\infty`$, the near pairs contribute $`\ell^4T^2`$, the far pairs $`\ell^4/2`$, and the upper bound $`2\ell`$: so $`\ell^4(T^2+\frac12)\le2\ell`$.

Numerically $`T\approx0.8833`$; the bound $`T\ge107/125=0.856`$ used for Theorem 2 comes from a polynomial lower bound for $`(1-t)^{1/3}`$.

## Formal verification

Lean proves both theorems for every $`B_3`$ set, finite or infinite, with the definitions of the formal statement of the problem in formal-conjectures: the sum of a multiset of three elements determines the multiset, and the lower limit is the `liminf` of $`|A\cap[1,N]|/N^{1/3}`$ along the natural numbers, with $`T`$ written as an interval integral. It also proves the counting bound, the two lower bounds, the area estimates, the finiteness of the lower limit and the forms without the lower limit. Problem 41 and its record, Parobek's bounds and O'Bryant's sentence on odd $`h`$ are cited and lie outside Lean, as does the bound $`1.5155`$, our computation from the constants of White and of Rechnitzer.

[The bound ℓ³(T² + 1/2) ≤ 2](lean/BThreeLowerLimit/Main.lean#L253 "BThreeLowerLimit.main") · [The bound ℓ ≤ 59/50](lean/BThreeLowerLimit/Main.lean#L289 "BThreeLowerLimit.main_numeric") · [Few sums in windows for a B3 set](lean/BThreeLowerLimit/Counting.lean#L254 "BThreeLowerLimit.moments_upper") · [The lower sum of the area](lean/BThreeLowerLimit/Profile.lean#L14 "BThreeLowerLimit.area_le")

[Guide](GUIDE.pdf) · [Research note](b3-lower-limit.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BThreeLowerLimit`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
