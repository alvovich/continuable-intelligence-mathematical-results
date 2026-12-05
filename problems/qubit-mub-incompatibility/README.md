# The least depolarising robustness of two orthonormal bases of C^3

We settle the case $`d=3`$ of the conjecture of Designolle, Farkas and Kaniewski on the most incompatible pairs of rank-one projective measurements: over all pairs of orthonormal bases of $`\mathbb C^3`$ the least incompatibility depolarising robustness is $`\eta_3=\tfrac12\bigl(1+\tfrac{\sqrt2}{3+\sqrt2}\bigr)`$, and the pair qMUB attains it; in every dimension $`d`$ we prove the conjectured lower bound $`\eta_d`$ for two classes of pairs of bases. The problem comes from a list of open problems drawn from the research literature. Designolle, Farkas and Kaniewski compute the value $`\eta_d`$ of the pair qMUB, two bases that are mutually unbiased on a plane and equal on its orthogonal complement, and conjecture that "this pair is among the most incompatible pairs of rank-one projective measurements under $`\eta^{\mathrm d}`$ for all dimensions", supported by an optimisation in dimension three and random instances in dimensions four and five [Source paper, Section IV.C.2](https://arxiv.org/abs/1906.00448v5). For $`d=2`$ they prove that the least value over all pairs of measurements is $`1/\sqrt2`$, attained by mutually unbiased bases. For $`d\ge4`$ the conjecture is not decided here.

## Result

Let $`a=(a_i)`$, $`b=(b_j)`$ be orthonormal bases of $`\mathbb C^d`$, with measurements $`A_i=|a_i\rangle\langle a_i|`$, $`B_j=|b_j\rangle\langle b_j|`$ and overlaps $`c_{ij}=|\langle a_i,b_j\rangle|`$. Two families of matrices are jointly measurable if they are the marginals $`\sum_jG_{ij}`$, $`\sum_iG_{ij}`$ of positive semidefinite matrices $`G_{ij}`$. The pair depolarised with $`\eta\in[0,1]`$ consists of $`\eta A_i+\frac{1-\eta}d\mathbf 1`$ and $`\eta B_j+\frac{1-\eta}d\mathbf 1`$, and the robustness $`\eta^{\mathrm d}_{a,b}`$ is the supremum of the $`\eta\in[0,1]`$ for which it is jointly measurable. Put

```math
\eta_d=\frac12\Bigl(1+\frac{\sqrt2}{d+\sqrt2}\Bigr).
```

A pair of bases of $`\mathbb C^3`$ is a pair qMUB if its overlap matrix $`(\langle a_i,b_j\rangle)`$ is $`\begin{pmatrix}1/\sqrt2&1/\sqrt2\\1/\sqrt2&-1/\sqrt2\end{pmatrix}\oplus(1)`$.

**Theorem 1 (dimension three).** (a) For all orthonormal bases $`a,b`$ of $`\mathbb C^3`$ the pair depolarised with $`\eta=\eta_3`$ is jointly measurable. (b) $`\eta^{\mathrm d}_{a,b}=\eta_3`$ for every pair qMUB, and the supremum is attained. (c) $`\eta_3`$ is the least element of the set of the numbers $`\eta^{\mathrm d}_{a,b}`$ over all pairs of orthonormal bases of $`\mathbb C^3`$.

**Theorem 2 (every dimension).** Let $`a,b`$ be orthonormal bases of $`\mathbb C^d`$, $`d\ge1`$, such that (a) all overlaps but one, which is arbitrary, are at most $`697/1000`$, or (b) two overlaps in different rows and columns are at least $`1/\sqrt2`$ and all the others are at most $`681/1000`$. Then the pair depolarised with $`\eta_d`$ is jointly measurable, and $`\eta^{\mathrm d}_{a,b}\ge\eta_d`$.

Theorem 2 is a lower bound on two classes and says nothing about a minimiser in dimension $`d\ge4`$; the pair qMUB of $`\mathbb C^d`$ is in neither class. The note also compares Theorem 2 with the measurement-dependent bound (C12) of the source: it gives an exact criterion for (C12) to reach $`\eta_d`$ and exhibits pairs of $`\mathbb C^4`$ and $`\mathbb C^5`$ in the classes, and pairs of $`\mathbb C^3`$, at which (C12) stays below $`\eta_d`$.

## How the proof works

- **Cells.** The matrices $`A_i+B_j+\sqrt2\{A_i,B_j\}`$ have row sums $`(d+2\sqrt2)A_i+\mathbf 1`$ and column sums $`(d+2\sqrt2)B_j+\mathbf 1`$, and $`\frac{d+2\sqrt2}{2d+2\sqrt2}=\eta_d`$. So if Hermitian corrections $`N_{ij}`$ with zero row and column sums make all cells $`A_i+B_j+\sqrt2\{A_i,B_j\}+N_{ij}`$ positive semidefinite, then the cells divided by $`2d+2\sqrt2`$ realise joint measurability at $`\eta_d`$. With $`N=0`$ this works when all $`c_{ij}^2\le\frac12`$.
- **Large overlaps and pivots.** An overlap above $`1/\sqrt2`$ is large; two large overlaps never share a row or a column. Corrections built on a matching of large overlaps (pivots) with explicit weights, and Bessel's inequality in each pivot cell, give the two classes of Theorem 2: one pivot for (a), two pivots for (b).
- **Dimension three.** In $`\mathbb C^3`$ the pairs split by their large overlaps: three on a diagonal (three pivots), two with small neighbours (two or three pivots), at most one, and two with a large neighbour. The last two cases use four more rank-one corrections along vectors that lie in two cell planes at once, a cofactor identity of unitary $`3\times3`$ matrices, and a phase lemma that enters only through the triangle inequality.
- **Certificates.** The remaining polynomial inequalities in two or three variables are certified in exact rational arithmetic by nonnegative coefficients in Bernstein bases of rectangles or in powers of shifted variables, with $`\sqrt2`$ replaced by a rational bound or kept as a symbol.
- **Upper bound.** For a pair qMUB, $`A_3=B_3`$ and $`Q=A_1+A_2=B_1+B_2`$. With $`\lambda=1+1/\sqrt2`$, the matrices $`X_i=\frac\lambda2Q-A_i`$ $`(i\le2)`$, $`X_3=(1-\frac\lambda2)Q`$ and the same $`Y_j`$ for $`b`$ have $`X_i+Y_j\succeq0`$. Weak duality then reads $`2\bigl(\eta(\lambda-2)+\frac{1-\eta}3\lambda\bigr)\ge0`$, that is, $`\eta\le\eta_3`$.

For the pair qMUB itself the corrections can be zero (a substitution into the cell criterion): $`A_3=B_3`$ makes the cell $`(3,3)`$ equal to $`(2+2\sqrt2)A_3`$, the cells $`(i,3)`$ and $`(3,j)`$ with $`i,j\le2`$ are sums of two orthogonal projections, and the four cells of the plane have $`c_{ij}^2=\frac12`$. So the qMUB pair is jointly measurable at $`\eta_3`$, and by the dual point at no larger $`\eta`$; the source gives $`\eta^{\mathrm d}_{\mathrm{qMUB}}(3)\approx0.6602`$.

## Formal verification

Lean proves both theorems, the comparison with (C12) as a statement about its right-hand side, and every lemma and proposition of the note: the corrections, the pivot lemmas, the cofactor and phase bounds, the four-ray lemma, the two hard cases of dimension three and the weak-duality upper bound. The polynomial certificates are checked in Lean as exact identities with nonnegative coefficients. The robustness is defined in Lean as the supremum over $`\eta\in[0,1]`$, as in the source, and rank-one projective measurements are shown to be exactly the measurements of orthonormal bases. Cited from the source and not formalised: the conjecture and the value (80) of the pair qMUB for $`d\ge4`$, the theorem for $`d=2`$, and the bound (C12) as a lower bound for the robustness. The case of small overlaps (all at most $`1/\sqrt2`$) follows from (C12) by Proposition 3(a) of the note, and is not claimed as new.

[Dimension three: the least robustness is attained by qMUB](lean/QubitMub/Main.lean#L65 "QubitMub.main") · [Two classes of pairs in every dimension](lean/QubitMub/Main.lean#L79 "QubitMub.mainEvery") · [When the bound (C12) reaches the conjectured value](lean/QubitMub/Extras.lean#L103 "QubitMub.le_sourceBound_iff") · [Corrections on a matching of large overlaps](lean/QubitMub/Bilinear.lean#L204 "QubitMub.jointlyMeasurable_of_matching")

[Guide](GUIDE.pdf) · [Research note](qubit-mub-incompatibility.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `QubitMub`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
