# Windowed Anderson acceleration of an affine map below the numerical radius

We answer the question of Lerman and Zhang on nonspectraloid matrices exactly as they posed it: for every real matrix $`W`$ whose spectral radius $`\rho(W)`$ is smaller than its numerical radius $`w(W)<1`$, Anderson acceleration with any fixed memory $`m`$, applied to the maps $`x\mapsto Wx+b`$, has a root-linear factor below $`w(W)`$, uniformly over all $`b`$ and all starting points, whatever moments the touching set of the numerical range carries. Lerman and Zhang prove that the factor is at most $`w(W)`$ and uniformly below it when the touching set carries no probability measure with the cosine moments $`w^j`$, $`1\le j\le m`$, and ask: "for a nonspectraloid matrix, is the factor uniformly below $`w(W)`$ even when the touching set carries the prescribed moments?" [Source paper, introduction and concluding remarks](https://arxiv.org/abs/2610.30073v1). For every real matrix with $`0<w(W)<1`$ we also characterise when such a uniform improvement holds.

## Result

Let $`W\in\mathbb R^{n\times n}`$, $`b\in\mathbb R^n`$, $`g(x)=Wx+b`$ and $`r(x)=g(x)-x`$, with the Euclidean norm. A run of AA($`m`$) is a sequence $`x_0,x_1,\dots`$ such that for every $`k`$ there are coefficients $`\alpha_j`$, $`k-\min(m,k)\le j\le k`$, with sum one, which minimise $`\|\sum_j\alpha_jr_j\|`$ among all such coefficients, $`r_j=r(x_j)`$, and $`x_{k+1}=\sum_j\alpha_jg(x_j)`$; AA(0) is the fixed-point iteration. The numerical radius is $`w(W)=\sup\{|z^*Wz|:z\in\mathbb C^n,\|z\|=1\}`$.

**Theorem 1.** Let $`\rho(W)<w(W)<1`$ and $`m\ge0`$. There are $`K`$ and $`0<\tau<w(W)`$ such that for every $`b`$ and every run of AA($`m`$) for $`x\mapsto Wx+b`$

```math
\|r_k\|\le K\tau^k\|r_0\|\quad\text{for all }k,\qquad \limsup_k\|x_k-z\|^{1/k}\le\tau\quad\text{for every }z\text{ with }Wz+b=z .
```

**Theorem 3.** Let $`0<w=w(W)<1`$ and $`m\ge0`$. The following are equivalent: (i) there are $`K`$ and $`0<\tau<w`$ as in Theorem 1; (ii) every run of AA($`m`$), for every $`b`$, has $`\|r_k\|/w^k\to0`$; (iii) there is no subspace $`V`$ with $`WV\subseteq V`$ and $`\|Wv\|=w\|v\|`$ on $`V`$ that contains a vector $`v\ne0`$ with $`\langle v,W^jv\rangle=w^{2j}\|v\|^2`$ for $`1\le j\le m`$.

Under the hypotheses of Theorem 1 there are also $`p`$ and $`c<1`$ with $`\|r_{k+p}\|\le c\,w(W)^p\|r_k\|`$ for all $`k`$ and all runs (Theorem 4). Uniform means that one pair $`K,\tau`$ serves every $`b`$ and every run; the constants come from a compactness argument and are not explicit. For the matrix $`W=B\oplus(-B)`$, $`B=\bigl[\begin{smallmatrix}0.36&0.72\\0&0.36\end{smallmatrix}\bigr]`$, which Lerman and Zhang single out with $`m=1`$, $`w(W)=18/25`$ and $`\rho(W)\le9/25`$, so Theorem 1 applies for every $`m`$.

## How the proof works

Write $`w=w(W)`$ and $`A=w^{-1}W`$.

- **The run as a sequence.** The mixed residual $`Y_k`$ of step $`k`$ is orthogonal to $`r_i-Y_k`$ for every $`i`$ in the window, and $`r_{k+1}=WY_k`$. With $`y_k=w^{-k}Y_k`$ this gives the window relations $`\langle y_{s+j+1},Ay_s\rangle=w^j\|y_{s+j+1}\|^2`$, $`0\le j\le m`$, and the membership $`y_{s+1}=\sum_j\alpha_jw^{-j}Ay_{s-j}`$ with $`\sum_j\alpha_j=1`$.
- **The numerical radius on sequences.** If $`|\langle z,Tz\rangle|\le w\|z\|^2`$, then $`|\sum_{t<L}\langle x_{t+1},Tx_t\rangle|\le w\sum_{t<L}\|x_t\|^2`$ for every finitely supported sequence: apply the hypothesis to the discrete Fourier transforms of $`x`$ and sum.
- **Energy of the defect.** The defect $`a_t=2y_{t+1}-Ay_t-A^{\mathsf T}y_{t+2}`$ of a sequence with $`\langle y_{t+1},Ay_t\rangle=\|y_{t+1}\|^2`$ has $`\sum_t\|a_t\|^2\le8\|y_0\|^2`$, from the nonnegative quadratic form $`|u|^2-\sum_t\langle u_{t+1},Au_t\rangle`$.
- **Limits without defect.** A defect-free sequence with the window relations has unit norms and the Gram band $`\langle z_{b+d+2},z_{b+1}\rangle=w^{d+1}`$ for $`d<m`$. The window matrix $`(w^{|\ell-j|}w^{-j})_{\ell,j\le m}`$ is nonsingular, so in a limit of runs the membership coefficients tend to $`(1,0,\dots,0)`$, and the limit becomes a ceiling orbit: unit vectors with $`x_{t+1}=Ax_t`$, $`A^{\mathsf T}x_{t+1}=x_t`$ and $`\langle x_j,x_0\rangle=w^j`$ for $`j\le m`$.
- **Compactness.** If no ceiling orbit exists, every window of fixed length $`M`$ carries defect energy at least $`\varepsilon\|y_1\|^2`$; with the energy bound this gives $`\sum_{t}\|y_{k+t}\|^2\le C\|y_k\|^2`$, hence $`\|y_k\|^2\le(1-1/C)^kC\|y_0\|^2`$ and the rate $`\tau=w\sqrt{1-1/C}`$. Errors follow from $`(1-w)\|x-z\|\le\|r(x)\|`$.
- **Where $`\rho(W)<w(W)`$ enters.** A ceiling orbit gives $`\|W^tv\|=w^t`$ for a unit vector $`v`$, so $`w\le\rho(W)`$ by Gelfand's formula. For Theorem 3, a ceiling orbit spans a subspace as in (iii), and conversely such a subspace and vector give a run with $`r_k=W^kv`$, the fixed-point iteration from $`0`$ for $`b=v`$.

## Formal verification

Lean verifies Theorems 1, 3 and 4 as stated, with all quantifiers over $`n`$, $`m`$, $`W`$, $`b`$ and runs, and every lemma and proposition of the argument: the Fourier inequality, the rescaled run, the defect energy, the Gram band, the nonsingular window matrix, the limit orbit, the window and tail bounds, the decay, the Gelfand step and the subspace correspondence. It also verifies that runs exist, $`w(W)=18/25`$ and $`\rho(W)\le9/25`$ for the example of Lerman and Zhang, and that Theorem 1 applies to it for every $`m`$. The results of Lerman and Zhang quoted in the lead (their Theorems 5.1 and 5.4 and the question) are cited from their paper, which we read; the window relations, the energy identity, the adjoint relation and the Gram band are taken from their proofs, where the last two appear for periodic runs, and the step that is added here is compactness in place of periodicity. The note argues outside Lean that condition (iii) is equivalent, by the spectral theorem for orthogonal maps, to the moment condition of Lerman and Zhang on the phases of $`w^{-1}W|_V`$.

[Uniform rate below the numerical radius](lean/AndersonCeiling/Main.lean#L107 "AndersonCeiling.main") · [Characterisation of the uniform improvement](lean/AndersonCeiling/Main.lean#L247 "AndersonCeiling.main_ceiling") · [Block form](lean/AndersonCeiling/Extras.lean#L98 "AndersonCeiling.block_form") · [The example of Lerman and Zhang](lean/AndersonCeiling/Sanity.lean#L108 "AndersonCeiling.example_uniformlyBelow")

[Guide](GUIDE.pdf) · [Research note](anderson-numerical-radius.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `AndersonCeiling`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
