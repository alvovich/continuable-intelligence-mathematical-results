# Best two-column Nyström approximation for a double spectrum

Amsel and coauthors ask how the largest best-column Nyström error at a prescribed spectrum compares with the expected error under volume sampling. Here both values are computed for four eigenvalues with two equal pairs and two selected columns. [Simons workshop report, §4.2](https://arxiv.org/abs/2602.05394v3)

## Result

Let a real symmetric positive definite matrix have eigenvalues $`(a,a,b,b)`$ with $`0\lt a\lt b`$. For each matrix in this orthogonal orbit, take the least Nyström trace error over its six pairs of columns. Let $`x_2`$ be the largest such minimum over the orbit, and $`y_2`$ the mean trace error when a pair is sampled with probability proportional to its principal determinant.

Writing $`q=b/a-1`$, the exact comparison is

```math
s_*=\frac{q+1}{4}\left(3-\sqrt{\frac{5q+2}{q+2}}\right),
\qquad x_2=\frac{b}{s_*}\lt y_2=\frac{6b(q+2)}{q^2+6q+6}.
```

An explicit orthogonal matrix attains the maximum. For eigenvalues $`(1/3,1/3,1,1)`$ the two values are $`2(3+\sqrt3)/9`$ and $`12/11`$.

## Computing the worst orthogonal orientation

- **Express all six errors with one plane.** Scale to $`b=1`$. The inverse matrix has the form $`K^{-1}=I+qP`$, with $`P`$ the projection onto a two-dimensional plane in $`\mathbb R^4`$. If $`I`$ is the sampled pair and $`J`$ its complement, the Nyström error is the trace of the inverse of the $`J`$-principal block of $`K^{-1}`$. Choose orthonormal vectors spanning the plane and write their two-row minors as $`p_{ij}`$. Let $`u`$ and $`v`$ be the squared minors of $`J`$ and $`I`$. The reciprocal error is
  $`[1+q+q(q+1)u-qv]/[2+q+qu-qv]`$.
- **Optimize under the plane constraints.** The squared minors sum to one. The Plücker identity implies that the largest absolute product of complementary minors equals the sum of the other two. If all six reciprocal errors were smaller than $`s_*`$, the resulting strict linear inequalities in $`u,v`$, summed using that product identity, would contradict their normalization. Thus some pair always has error at most $`1/s_*`$.
- **Attain the bound and compare it with sampling.** The note gives a real orthogonal matrix whose complementary squared-minor pairs have the form $`(M,M),(M,M),(H,0)`$ with $`4M+H=1`$. Its best pair attains the universal bound. Jacobi's complementary-minor formula then expresses the determinant weights through the same inverse blocks. Summing over the six pairs yields the displayed mean, and direct comparison proves strictness for every $`q\gt 0`$.

The general determinant-weighted identity $`y_k=(k+1)e_{k+1}(\lambda)/e_k(\lambda)`$ is classical. The note derives it by counting principal minors. The formal proof uses the four-dimensional block calculation for the stated spectrum. Spectra with other multiplicities or other numbers of selected columns are outside this exact minimax formula.

## Formal verification

Lean verifies the principal-block identities, the strict bound, its attaining matrix, the determinant-weighted mean and the scaling argument. The arbitrary-dimensional volume-sampling identity is supplied in the research note.

[Exact errors for the general double spectrum](lean/VolumeSamplingGap/Scaling.lean#L124) · [Orthogonal matrix attaining the optimum](lean/VolumeSamplingGap/Extremum.lean#L103)

[Guide](GUIDE.pdf) · [Research note](volume-sampling-gap.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `VolumeSamplingGap`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
