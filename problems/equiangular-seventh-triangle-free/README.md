# Equiangular lines at angle arccos(1/7) with a triangle-free negative graph in a Perron switching

We settle the case $`k=3`$ of the conjecture of Ge and Liu on equiangular lines for the configurations of a class that we define: if $`n`$ unit vectors in $`\mathbb R^d`$ have pairwise inner products $`\pm\frac17`$, and for some choice of signs that is a Perron switching the graph of the pairs with inner product $`-\frac17`$ has no triangle, then $`n\le\max\{1128,\lfloor4(d-1)/3\rfloor\}`$. Their Conjecture 5.1, "Balla's conjecture for $`1/\alpha`$ is odd", reads: "For integer $`k\geq 1`$, we have $`N_{\frac{1}{2k+1}}(d)\leq \max\left\{\binom{4k^2+4k}{2},\left\lfloor\frac{(k+1)(d-1)}{k}\right\rfloor\right\}`$, for any $`d\geq 1`$", where $`N_\alpha(d)`$ is the maximum number of equiangular lines in $`\mathbb R^d`$ with common angle $`\arccos\alpha`$ [Source paper, §5 Conjecture 5.1](https://arxiv.org/abs/2606.29392v1). It is the case of odd $`1/\alpha`$ of Conjecture 1.7 of Balla, who writes that "it would already be very interesting to see if it holds in the case where $`1/\alpha`$ is an odd integer" [Balla's conjecture, Conjecture 1.7](https://arxiv.org/abs/2110.15842v5). The case $`k=3`$ for all configurations is not decided here.

## Result

A *code* is a family $`v=(v_1,\dots,v_n)`$ of unit vectors in $`\mathbb R^d`$ with $`\langle v_i,v_j\rangle\in\{\frac17,-\frac17\}`$ for $`i\ne j`$; $`n`$ equiangular lines with angle $`\arccos\frac17`$ are the same thing as a code of size $`n`$ (Ge and Liu, Lemma 3). Its *negative graph* $`G(v)`$ joins $`i\ne j`$ when $`\langle v_i,v_j\rangle=-\frac17`$. For signs $`\sigma\in\{1,-1\}^n`$ the family $`\sigma v=(\sigma_1v_1,\dots,\sigma_nv_n)`$ is again a code, a *switching* of $`v`$. The code is *Perron* if some $`x\ge0`$ with $`\sum_ix_i^2=1`$ satisfies

```math
\Big\|\sum_iz_iv_i\Big\|^2\le\Big\|\sum_ix_iv_i\Big\|^2\sum_iz_i^2\qquad\text{for every } z\in\mathbb R^n,
```

that is, the Gram matrix has a nonnegative top eigenvector. The class $`\mathcal T`$ consists of the codes $`v`$ for which some $`\sigma`$ makes $`\sigma v`$ Perron with $`G(\sigma v)`$ free of triangles.

**Theorem 1.** For all $`n,d\in\mathbb N`$ and every code $`v`$ of $`n`$ vectors in $`\mathbb R^d`$ in the class $`\mathcal T`$,

```math
n\le\max\Big\{1128,\Big\lfloor\frac{4(d-1)}3\Big\rfloor\Big\}.
```

**Proposition 2.** (i) For every $`n\ge1129`$ the vectors $`v_i=\sqrt{6/7}\,e_{i+1}+\sqrt{1/7}\,e_0`$ in $`\mathbb R^{n+1}`$ form a code in $`\mathcal T`$, so the hypotheses of Theorem 1 can be met for every $`n\ge1129`$. (ii) Every code of $`n\ge1`$ vectors has a Perron switching; the condition of the class is that one of them has a triangle-free negative graph. (iii) $`\binom{4\cdot3^2+4\cdot3}{2}=1128`$ and $`\lfloor(3+1)(d-1)/3\rfloor`$ is the natural-number expression $`4(d-1)/3`$ for $`d\ge1`$, so the bound is the conjectured one at $`k=3`$.

## How the proof works

Let $`A`$ be the adjacency matrix of the negative graph $`G`$ of the Perron switching, $`J`$ the all-ones matrix, $`Q=3I+\frac12J-A`$ and $`m(G)`$ the multiplicity of the eigenvalue $`3`$ of $`A`$.

- **Gram matrix and graph (Lemma 3).** $`\langle v_i,v_j\rangle=\frac27Q_{ij}`$, so $`Q`$ is positive semidefinite, $`n\le d+\dim\ker Q`$ by rank-nullity, and $`\dim\ker Q\le m(G)+1`$. It remains to show $`\dim\ker Q\le n/4-1`$ for $`n\ge1129`$; then $`3n+4\le4d`$.
- **Degree from the Perron vector (Lemmas 4 and 5).** The top eigenvalue $`\lambda`$ of the Gram matrix satisfies $`\lambda\ge(n+48)/49`$, and the projection inequality $`(\lambda-24)\frac{n+48}{49}\le\lambda(\lambda^2-24\frac{n+48}{49})x_r^2`$, proved by expanding a squared norm in the tensor square, bounds the smallest coordinate of the Perron vector from below. With the eigenvalue equation at a vertex of maximal degree this gives $`\Delta\le31`$ for $`n\ge1129`$, and positive semidefiniteness of $`Q`$ on a test vector improves it to $`\Delta\le9`$.
- **Few eigenvectors (Lemmas 6 and 7).** If $`y^{\mathsf T}Ay\le3y^{\mathsf T}y`$ for all $`y`$, an eigenvector for $`3`$ can be taken nonnegative and lives on components with a vertex of degree at least $`3`$, so $`4m(G)\le n`$ and $`\dim\ker Q\le n/4-1`$. If some small set supports a vector with $`y^{\mathsf T}Ay>3y^{\mathsf T}y`$, eigenvectors for $`3`$ vanishing near it vanish, and $`m(G)\le n/4-2`$.
- **A cubic trace bound (Lemma 8).** If the Rayleigh bound holds on every ball of radius $`2`$, then for every real $`c\ne3`$, $`m(G)\le\sum_v\big((A^3)_{vv}+(3-2c)d_v+3c^2\big)/\big(6(3-c)^2\big)`$, by Bessel's inequality for a polynomial in $`A`$ that fixes the eigenvectors. Without triangles $`(A^3)_{vv}=0`$, and $`c=0`$ gives $`m(G)\le\sum_vd_v/18`$.
- **Local tests and discharging (Lemmas 9 to 11).** Test vectors on stars, balls of radius two and pairs of balls, pushed from non-backtracking trees, turn the Rayleigh bound into numerical conditions on degrees ($`d_r\le9`$, $`s_v=\sum_{u\sim v}1/(10-d_u)<1`$, and an edge condition). A discharging argument, whose per-vertex arithmetic is a fixed list of integer inequalities independent of $`n`$, then gives $`\sum_vd_v\le\frac{223}{50}n`$, so $`m(G)\le\frac{223}{900}n\le\frac n4-2`$ for $`n\ge900`$.
- **Assembly (Propositions 12 and 13).** A smallest set closed under adjacency that carries a vector violating the Rayleigh bound gives a subgraph in which every small set has an exit edge; there the stages of Lemma 11 apply, and restriction embeds the eigenspace of $`G`$ into that of the subgraph.

**Example (ours).** For $`n=1200`$ the proof gives $`\dim\ker Q\le n/4-1=299`$ (the discharging bound is $`\frac{223}{900}\cdot1200=297.3\ldots\le298=n/4-2`$), so $`1200\le d+299`$ and $`d\ge901`$, which is exactly $`\lfloor4(901-1)/3\rfloor=1200`$. The star test shows where the constant $`9`$ comes from: weight $`3`$ at a vertex $`r`$ and $`1`$ at its $`d_r`$ neighbours gives $`y^{\mathsf T}Ay-3y^{\mathsf T}y=6d_r-3(9+d_r)=3d_r-27`$, positive for $`d_r=10`$.

## Formal verification

Lean proves Theorem 1 for all $`n`$ and $`d`$, with codes in $`\mathbb R^d`$ as maps into Euclidean space, the Perron condition as a nonnegative maximiser on the unit sphere and the triangle condition as Mathlib's clique-freeness, and also Proposition 2, Lemmas 3 to 11 and Propositions 12 and 13. The arithmetic of the discharging lemma is a fixed list of integer inequalities, independent of $`n`$, proved by `omega`. Cited from Ge and Liu and from Balla: the conjecture, the correspondence between equiangular lines and codes (Ge and Liu, Lemma 3), and Balla's bound $`N_\alpha(r)\le\max\big(\binom{1/\alpha^2-1}{2},2r\big)`$ (Theorem 1.2). The earlier cases $`\alpha=1/3,1/5,1/(1+2\sqrt2)`$ of Balla's conjecture and its failure for infinitely many $`\alpha`$ are cited as stated by Ge and Liu, not read in the originals. Our reading of the two sources, outside Lean: the note compares its lemmas with the steps of these papers (for example, Lemma 4(iv) with Balla's Theorem 2.1 at $`\alpha=\frac17`$, and Lemma 3 with equation (4) and Lemma 3 of Ge and Liu); the Lean proofs do not rely on these comparisons.

[Balla's bound at angle 1/7 for the triangle-free class](lean/EquiangularSeventh/Main.lean#L13 "EquiangularSeventh.main") · [The class is not empty for every n ≥ 1129](lean/EquiangularSeventh/Sanity.lean#L17 "EquiangularSeventh.statement_hyps") · [The projection inequality at α = 1/7](lean/EquiangularSeventh/Perron.lean#L104 "EquiangularSeventh.GramBridge.balla") · [The cubic bound on the multiplicity of 3](lean/EquiangularSeventh/CubicBound.lean#L163 "EquiangularSeventh.CubicBound.finrank_le_cubic")

[Guide](GUIDE.pdf) · [Research note](equiangular-seventh-triangle-free.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `EquiangularSeventh`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
