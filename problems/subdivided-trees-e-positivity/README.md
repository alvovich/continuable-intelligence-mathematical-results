# Subdivided trees that are not e-positive

We settle the case of the trees obtained from a finite tree by subdividing every edge once and attaching two leaves at a vertex $`r`$ with at least two neighbours, of the conjecture of Dahlberg, She and van Willigenburg that a tree with a vertex of degree at least four is not $`e`$-positive: these trees have such a vertex, namely $`r`$, and they are not $`e`$-positive. The conjecture reads: "If $`T`$ is an $`n`$-vertex tree with a vertex of degree $`d\ge4`$, then $`T`$ is not $`e`$-positive." [Source paper, Further avenues](https://arxiv.org/abs/1901.02468). The theorem holds for every vertex $`r`$ of every tree with at least three vertices, also when the new tree has no vertex of degree four, and it computes one coefficient exactly: the coefficient of $`e_{(3,2^t)}`$, about which Li asks for trees with a partition into connected parts of every type.

## Result

For a finite graph $`G`$ on $`V`$, the chromatic symmetric polynomial in $`N`$ variables is $`X_G=\sum_\kappa\prod_{v\in V}x_{\kappa(v)}`$, the sum over the proper colourings $`\kappa:V\to\{1,\ldots,N\}`$. With $`N=|V|`$, $`G`$ is $`e`$-positive if $`X_G=\sum_{\lambda\vdash|V|}c_\lambda e_\lambda`$ with all $`c_\lambda\ge0`$, where $`e_\lambda`$ is a product of elementary symmetric polynomials. For a graph $`G`$ and a vertex $`r`$, $`T(G,r)`$ is the graph on $`V\sqcup E(G)\sqcup\{\ell_1,\ell_2\}`$ in which each edge of $`G`$ becomes a vertex joined to its two ends, and $`\ell_1,\ell_2`$ are joined to $`r`$.

**Theorem 1.** If $`G`$ is a tree with at least three vertices and $`r`$ is a vertex of $`G`$, then $`T(G,r)`$ is not $`e`$-positive.

**Theorem 2.** Let $`G`$ be a tree on $`V`$, $`r\in V`$ and $`t=|V|-1`$. There are real $`c_\lambda`$ with $`X_{T(G,r)}=\sum_{\lambda\vdash2|V|+1}c_\lambda e_\lambda`$ in $`2|V|+1`$ variables, and for every such family

```math
c_{(3,2^t)}=3-\sum_{v\ne r}2^{\deg_G v} .
```

If $`|V|\ge3`$, then $`c_{(3,2^t)}\lt0`$.

$`T(G,r)`$ is a tree with $`2|V|+1`$ vertices, and $`r`$ has degree $`\deg_G r+2`$ in it; so $`r`$ has degree at least four exactly when it has at least two neighbours in $`G`$, and then Theorem 1 is an instance of the conjecture.

## How the proof works

- **Coding the tree.** Listing the vertices of $`G`$ by distance from $`r`$ gives a parent map $`\pi`$ with $`\pi(k)\le k`$ and an isomorphism of $`T(G,r)`$ with a coded tree; isomorphic graphs have the same chromatic symmetric polynomial.
- **A point in the dual numbers.** Over $`\mathbb R[\eta]/(\eta^2)`$ give the first three variables the values $`x_0=-2\eta`$, $`x_1=1+\eta`$, $`x_2=-1+\eta`$ and the others $`0`$. Since $`(1-2\eta z)(1+(1+\eta)z)(1+(-1+\eta)z)=1-z^2+2\eta z^3`$, one has $`e_1=0`$, $`e_2=-1`$, $`e_3=2\eta`$ and $`e_k=0`$ for $`k\ge4`$. So for a partition $`\lambda`$ of $`2t+3`$ the value of $`e_\lambda`$ is $`(-1)^t2\eta`$ for $`\lambda=(3,2^t)`$ and $`0`$ otherwise.
- **Transfer along the tree.** Summing first over the colours of the subdivision vertices and of the two leaves, and then over the colours of the vertices of $`G`$ from the leaves inwards, a transfer identity on three colours gives the value of $`X_{T(G,r)}`$ at this point: $`(-1)^t2\eta\bigl(3-2\sum_{w\ne r}2^{\mathrm{ch}(w)}\bigr)`$, with $`\mathrm{ch}(w)`$ the number of children of $`w`$.
- **Comparison.** Since $`X_{T(G,r)}`$ is symmetric and homogeneous, an expansion in the $`e_\lambda`$ exists, and its value at the point is $`c_{(3,2^t)}(-1)^t2\eta`$. As $`\deg_Gw=1+\mathrm{ch}(w)`$ for $`w\ne r`$, Theorem 2 follows; each term of the sum is at least $`2`$, so the coefficient is at most $`3-2t\lt0`$, and an expansion with nonnegative coefficients is impossible.

For the path $`a-r-b`$ the tree $`T(G,r)`$ is the spider with legs $`2,2,1,1`$ at $`r`$, which has degree four. Substituting in Theorem 2 gives $`c_{(3,2,2)}=3-(2^1+2^1)=-1`$. For the same path with $`r=a`$ the new tree has maximum degree three, outside the conjecture, and $`c_{(3,2,2)}=3-(2^2+2^1)=-3`$.

## Formal verification

Lean proves Theorem 1 for every finite tree with at least three vertices and every vertex $`r`$, with the chromatic symmetric polynomial as a multivariate real polynomial and $`e`$-positivity as nonnegative coefficients in the basis of products of elementary symmetric polynomials; it proves the existence of the expansion and the exact value and sign of the coefficient in Theorem 2 without hypotheses on the expansion, the description of $`T(G,r)`$, the coding lemma, and the evaluation in the dual numbers. Outside Lean are the remarks on the literature: the checks of the conjecture for small trees and the coefficients for the spiders $`S(r,s,1,1)`$ in the source, the results of Tom, Zheng and Tang, Wang and Wang, Wolfgang's criterion (cited, not read, through Tom and through Tang, Wang and Wang), and Li's list and question; which of the trees $`T(G,r)`$ have a partition into connected parts of every type is not part of the Lean project.

[Subdivided trees are not e-positive](lean/SubdividedTrees/Main.lean#L136 "SubdividedTrees.main") · [The coefficient of e₍₃,₂ᵗ₎](lean/SubdividedTrees/Expansion.lean#L150 "SubdividedTrees.coeff_exists") · [Its sign](lean/SubdividedTrees/Coefficient.lean#L258 "SubdividedTrees.coeff_neg") · [The value at the dual-number point](lean/SubdividedTrees/Coded.lean#L85 "SubdividedTrees.aeval_chromatic")

[Guide](GUIDE.pdf) · [Research note](subdivided-trees-e-positivity.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SubdividedTrees`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
