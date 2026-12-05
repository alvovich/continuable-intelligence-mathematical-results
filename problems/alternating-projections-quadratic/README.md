# The right exponent for cyclic projections between sets defined by convex polynomials

We answer the question of Borwein, Li and Yao on the right exponent for cyclic projections exactly as they posed it, reading "the right exponent" as the largest exponent valid for all sets of the class: in $`\mathbb R^n`$, $`n\ge2`$, it is $`1/(2^n-2)`$ for sets defined by convex quadratic inequalities, and $`1/(2D^{n-1}-2)`$ for sets defined by convex polynomials of degree at most $`d\ge2`$, where $`D`$ is the largest even number $`\le d`$. Borwein, Li and Yao prove a sublinear rate for this class and write that "finding the right exponent when each set is defined by convex quadratic functions would be a good starting point" [Source paper, concluding section](https://arxiv.org/abs/1304.7965v2). The rate is exact for a pair of sets with one common point, and the best possible exponent of local error bounds for convex polynomial systems of degree at most $`d`$ is $`1/D^n`$, the value $`1/d^n`$ that the source suggests for even $`d`$.

## Result

A convex quadratic set is the solution set of finitely many inequalities $`x^{\mathsf T}Qx+c^{\mathsf T}x+d\le0`$ with positive semidefinite $`Q`$; a convex polynomial set of degree at most $`d`$ is the solution set of finitely many inequalities $`p(x)\le0`$ with polynomials $`p`$ of degree at most $`d`$ that are convex on $`\mathbb R^n`$. A sequence of cyclic projections for sets $`C_0,\dots,C_m`$ has $`x_{k+1}`$ the nearest point of $`C_{k\bmod(m+1)}`$ to $`x_k`$. An exponent $`\theta`$ is valid for a class if for all finitely many sets of the class with a common point and every sequence of cyclic projections there are a common point $`z`$ and $`M`$ with

```math
\|x_k-z\|\le Mk^{-\theta}\qquad\text{for all }k\ge1 .
```

**Theorem.** Let $`n\ge2`$.

- An exponent $`\theta`$ is valid for the convex quadratic sets in $`\mathbb R^n`$ if and only if $`\theta\le1/(2^n-2)`$.
- Let $`d\ge2`$ and $`D=2\lfloor d/2\rfloor`$. An exponent $`\theta`$ is valid for the convex polynomial sets of degree at most $`d`$ in $`\mathbb R^n`$ if and only if $`\theta\le1/(2D^{n-1}-2)`$.
- (Exactness.) For every even $`D\ge2`$ and $`e=2D^{n-1}-2`$ there are convex polynomial sets $`A,B`$ of degree at most $`D`$, convex quadratic if $`D=2`$, with $`A\cap B=\{0\}`$, and alternating projections $`a_k\in A`$, $`b_k\in B`$ with $`ck^{-1/e}\le\|b_k\|\le Ck^{-1/e}`$ for all $`k\ge1`$, for some $`c,C>0`$.

**Error bounds.** For $`n\ge1`$ and $`d\ge2`$, an exponent $`\tau`$ is valid for local error bounds, $`\mathrm{dist}(x,S)\le c\,(\max_j[p_j(x)]_+)^\tau`$ near every point of the solution set $`S`$ of every system of convex polynomials of degree at most $`d`$, if and only if $`\tau\le1/D^n`$.

In dimension one every exponent is valid for cyclic projections. For convex quadratic sets in the plane the right exponent is $`1/2`$. The theorem covers every number of sets and every starting point; constants depend on the sets.

## How the proof works

- **The slow pair.** With coordinates $`x_0,\dots,x_N`$, $`N=n-1`$, let $`A=\{x_i^D\le x_{i+1},\ 0\le i<N\}`$ and $`B=\{x_N\le0\}`$; then $`A\cap B=\{0\}`$. The projection of $`\gamma(s)=(s,s^D,\dots,s^{D^N})\in A`$ to $`B`$ is $`\beta(s)=(s,s^D,\dots,s^{D^{N-1}},0)`$, and the projection of $`\beta(\sigma)`$ to $`A`$ is $`\gamma(s)`$ for an $`s`$ with $`\sigma=s(1+Dx)`$, where explicit multipliers $`\lambda_j\ge0`$ certify the nearest point through the tangent inequality $`Da^{D-1}(z-a)\le z^D-a^D`$.
- **The rate of the pair.** The multipliers give $`s^e\le x\le D^{N-1}s^e`$ with $`e=2D^N-2`$, so $`s_k^{-e}`$ grows by an amount between two positive constants at each step, and $`s_k`$ is of order $`k^{-1/e}`$ from both sides. A sequence of cyclic projections that decays like $`k^{-1/e}`$ forbids every exponent larger than $`1/e`$.
- **Even degrees.** A convex polynomial cannot restrict to a line with odd degree $`\ge3`$, since it minus a tangent would be a nonnegative polynomial of odd degree; so degree $`d`$ behaves as degree $`D`$.
- **Error bound with exponent $`d^{-p}`$.** For functions that are convex and polynomial of degree at most $`d`$ on every line, on a space of dimension at most $`p`$: either a Slater point exists, or a theorem of the alternative gives multipliers whose combination $`F`$ vanishes to first order at a common point. A nonzero $`F\ge0`$ of degree $`d`$ pushes points within $`O(\varepsilon^{1/d})`$ of a proper subspace (a polynomial bounded on $`[0,t]`$ is bounded at $`1`$ by interpolation); a zero $`F`$ gives a linear constraint. Induction on the dimension gives the exponent $`d^{-p}`$.
- **Hölder regularity and the rate.** For cyclic projections the same argument gives a regularity $`\mathrm{dist}(u,\bigcap C_i)\le c\,\delta^{1/d^{n-1}}`$ for points within $`\delta`$ of every set, one dimension better: given points $`y_i\in C_i`$ within $`\delta`$, the first reduction to a proper subspace costs only $`O(\delta)`$. The Fejér inequality $`d_{t+1}^2\le d_t^2-r_t^2/N`$ and the recursion $`D_{t+1}\le D_t-\kappa D_t^{q}`$ give the rate $`t^{-1/(2d^{n-1}-2)}`$.
- **Sharp error bound.** The chain $`x_i^D\le x_{i+1}`$, $`x_N^D\le0`$ has solution set $`\{0\}`$, and at $`\gamma(t)`$ the residual is $`t^{D^n}`$ while the distance is at least $`t`$.

For $`n=2`$ and quadratics the pair is the parabola region $`x_0^2\le x_1`$ and the half-plane $`x_1\le0`$: the step reads $`\sigma=s+2s^3`$, so by direct substitution $`s^{-2}-\sigma^{-2}=4(1+s^2)/(1+2s^2)^2`$, close to $`4`$ for small $`s`$, and the rate is $`k^{-1/2}`$.

## Formal verification

Lean verifies all four statements with their quantifiers over the dimension, the degree, the number of sets and the sequences: both directions of the exponent for quadratic and for polynomial sets, the exact pair for every even degree, and both directions of the error-bound exponent. It also verifies every lemma and proposition of the note, the case of dimension one and the value $`1/2`$ in the plane. Read in the literature: the rate and local error bound of Borwein, Li and Yao with their chain example and their suggestion $`1/d^n`$, the exact rates of Ochiai, Sekiguchi and Waki, and the chain example of Li, Mordukhovich, Nghia and Pham. Cited, not read: the error bounds of Wang and Pang and of Yang (through the survey of T. P. Nguyen), Sturm's error bound and its optimality (through G. Pataki), the rate of Drusvyatskiy, Li and Wolkowicz (through Ochiai, Sekiguchi and Waki), and Kollár's work, to which the source attributes its example. The note argues outside Lean that the bound of Wang and Pang with the argument of the source gives the weaker valid exponent $`1/(2^{n+2}-2)`$ for convex quadratic sets.

[The right exponent for convex quadratic sets](lean/APQuadratic/Main.lean#L245 "APQuadratic.main") · [The right exponent for degree at most d](lean/APQuadratic/Main.lean#L228 "APQuadratic.main_degree") · [The exact slow pair](lean/APQuadratic/Main.lean#L126 "APQuadratic.main_exact") · [The best exponent of local error bounds](lean/APQuadratic/ErrorExponent.lean#L237 "APQuadratic.main_error")

[Guide](GUIDE.pdf) · [Research note](alternating-projections-quadratic.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `APQuadratic`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
