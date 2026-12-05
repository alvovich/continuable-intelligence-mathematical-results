# Parrilo's hierarchy over the copositive cone is strict at every step

We prove that every inclusion $`\mathcal K_n^{(r)}\subseteq\mathcal K_n^{(r+1)}`$ of Parrilo's sum-of-squares hierarchy over the copositive cone is strict for all $`n\ge5`$ and $`r\ge0`$, and that the entry level of the scaled Horn matrix takes every positive integer value, which answers the questions of Shen and Zhong and of Gulati, Nechita and Park exactly as they posed them. Shen and Zhong write that "whether *every* consecutive inclusion is strict, equivalently whether the entry-level function $`\iota(D):=\min\{r: DHD\in\mathcal K_5^{(r)}\}`$ attains every positive integer, is open" [Source paper, Remark 8.2](https://arxiv.org/abs/2608.27743v1), and Gulati, Nechita and Park ask "For $`n\ge5`$, is the inclusion $`\mathcal K_n^{(r)}\subseteq\mathcal K_n^{(r+1)}`$ strict for every $`r\ge1`$?" [Source paper, Question 8.21](https://arxiv.org/abs/2509.15201v4); Britz and Laurent repeat the question.

## Result

For a real symmetric $`n\times n`$ matrix $`M`$ put

```math
Q_M(x)=\sum_{i,j}M_{ij}\,x_i^2x_j^2,\qquad
\mathcal K_n^{(r)}=\Bigl\{M:\ \Bigl(\sum_ix_i^2\Bigr)^{r}Q_M\in\Sigma\Bigr\},
```

where $`\Sigma`$ is the set of sums of squares of real polynomials. The cones increase with $`r`$ and lie in the copositive cone. The Horn matrix $`H`$ is the symmetric $`5\times5`$ matrix with $`H_{ij}=1`$ if $`i=j`$ or $`i,j`$ are neighbours on the cycle $`1,2,3,4,5,1`$, and $`H_{ij}=-1`$ otherwise; $`D`$ runs over the diagonal matrices with positive diagonal.

**Theorem 1.**

- (a) $`\mathcal K_5^{(r)}\subsetneq\mathcal K_5^{(r+1)}`$ for every $`r\ge0`$.
- (b) For every integer $`s\ge1`$ there is $`a>0`$ such that $`\iota(D)=s`$ for $`D=\mathrm{diag}(a,1,1,1,1)`$.
- (c) $`\mathcal K_n^{(r)}\subsetneq\mathcal K_n^{(r+1)}`$ for every $`n\ge5`$ and every $`r\ge0`$.

Part (a) follows from (b), since $`\iota(D)=r+1`$ gives $`DHD\in\mathcal K_5^{(r+1)}\setminus\mathcal K_5^{(r)}`$, and (c) follows from (a) by repeating an index. The proof of (b) is an existence argument: for $`s\ge2`$ it gives no numerical value of $`a`$.

## How the proof works

- **Weights.** For $`w_i>0`$ the matrix $`DHD`$ with $`D=\mathrm{diag}(w_1^{-1},\dots,w_5^{-1})`$ lies in $`\mathcal K_5^{(r)}`$ exactly when $`P_w^rQ\in\Sigma`$, where $`P_w=\sum_iw_ix_i^2`$ and $`Q=Q_H`$ (substitute $`x_i\mapsto\sqrt{w_i}x_i`$).
- **An identity for level one.** For all real $`w`$, with indices modulo $`5`$,

```math
P_w\,Q=\sum_iw_i\,x_i^2\Bigl(\sum_jH_{ij}x_j^2\Bigr)^{2}+4\sum_i(w_{i-1}+w_{i+1}-w_i)\,x_{i-1}^2x_i^2x_{i+1}^2 ,
```

  so $`P_wQ\in\Sigma`$ when $`w_i\ge0`$ and $`w_i\le w_{i-1}+w_{i+1}`$; in particular $`H\in\mathcal K_5^{(1)}`$.
- **The Horn form is not a sum of squares, even after multiplying by $`x_1^{2r}`$.** If $`Q=\sum f^2`$, each $`f`$ is a quadratic form vanishing at $`e_i\pm e_j`$ whenever $`H_{ij}=-1`$, so $`f(e_i)=-f(e_j)`$; these pairs form a cycle of length five, which forces $`f(e_1)=0`$, while $`Q(e_1)=1`$. A factor $`x_1^2`$ divides every root in a representation of $`x_1^2G`$, so it can be removed.
- **Closedness.** For forms $`F_t`$ of degree $`2d`$ depending continuously on $`t`$, the set of $`t`$ with $`F_t\in\Sigma`$ is closed, because sums of squares of fixed degree form a closed convex cone.
- **The multiplier lemma.** Let $`U,V\in\Sigma`$ be quadratic forms, $`G`$ a form of even degree, $`r\ge0`$, $`a>0`$. If $`(U+sV)^rG\in\Sigma`$ for all $`s\ge a`$, then $`(U+sV)^{r+1}G\in\Sigma`$ for all $`s`$ in a neighbourhood of $`a`$. The proof works in the cone of binary forms $`f(u,v)`$ of degree $`r+1`$ with $`f(U,V)G\in\Sigma`$: a functional nonnegative on $`u(u+sv)^r`$ and $`v(u+sv)^r`$ for all $`s\ge a`$ is positive on $`(u+av)^{r+1}`$, by the monotonicity of $`s^{-(r+1)}y((u+sv)^{r+1})`$, and compactness and separation finish it.
- **Part (b).** Put $`U=x_1^2`$, $`V=x_2^2+\dots+x_5^2`$ and $`T_r=\{s:(U+sV)^rQ\in\Sigma\}`$. The identity with $`w=(1,s,s,s,s)`$ gives $`[\tfrac12,\infty)\subseteq T_r`$, and $`0\notin T_r`$ by the Horn lemma. With $`\alpha`$ the infimum of the $`a>0`$ with $`[a,\infty)\subseteq T_r`$, closedness gives $`\alpha>0`$ and $`[\alpha,\infty)\subseteq T_r`$, the multiplier lemma puts a neighbourhood of $`\alpha`$ into $`T_{r+1}`$, and minimality of $`\alpha`$ gives a point $`s`$ just below $`\alpha`$ in $`T_{r+1}\setminus T_r`$. Scaling back, $`\iota(\mathrm{diag}(s,1,1,1,1))=r+1`$.
- **Part (c).** If $`M^+`$ repeats the last row and column of $`M`$, then $`M^+\in\mathcal K_{n+1}^{(r)}`$ exactly when $`M\in\mathcal K_n^{(r)}`$: split each square root into its parts even and odd in $`x_n`$ and replace $`x_n^2`$ by $`x_n^2+x_{n+1}^2`$.

For $`s=1`$ the matrix $`D`$ is the identity: $`H\in\mathcal K_5^{(1)}`$ by the identity with $`w=(1,1,1,1,1)`$, and $`H\notin\mathcal K_5^{(0)}`$ by the Horn lemma, so $`\iota(I)=1`$.

## Formal verification

Lean proves the three answers in the form of the questions: some matrix lies in $`\mathcal K_5^{(r+1)}`$ and not in $`\mathcal K_5^{(r)}`$ for every $`r`$; for every $`s\ge1`$ some positive diagonal $`D`$ has $`s`$ as the least $`r`$ with $`DHD\in\mathcal K_5^{(r)}`$, also with $`D=\mathrm{diag}(a,1,1,1,1)`$; and $`\mathcal K_n^{(r)}\subsetneq\mathcal K_n^{(r+1)}`$ for all $`n\ge5`$, for every $`r\ge0`$ and so in the range $`r\ge1`$ of the question. It proves every lemma of the note, including the identity, the multiplier lemma, closedness and the duplication. A lemma on closed conic hulls of compact sets is copied from the package Sparse homogeneous moment extensions of this collection. Cited from the literature, outside Lean: the hierarchy of Parrilo and his result $`H\in\mathcal K_5^{(1)}`$ (cited, not read); Theorem 3.8 of Laurent and Vargas, which characterizes the scalings in $`\mathcal K_5^{(1)}`$; the theorems of Dickinson, Dür, Gijben and Hildebrand and of Schweighofer and Vargas (cited, not read; as stated by Shen and Zhong); Theorems 8.1, 3.1, 4.1 and 5.1 of Shen and Zhong, with strictness for $`r=1,2,3`$ and for infinitely many $`r`$, and the archive of their later article; and the consequences that Gulati, Nechita and Park derive from an affirmative answer, which are not checked. Reading of the source: that the condition of Laurent and Vargas is the one of the identity above, whose sufficient half the note proves with the same certificate; and that of the "equivalently" quoted from Shen and Zhong only the direction from (b) to (a) is used. Argued in the note: its proof uses none of the cited results. The closedness of these cones was formalized before, independently, in another public Lean repository.

[Strictness for 5 × 5 matrices at every level](lean/CopositiveHierarchy/Orbit.lean#L289 "CopositiveHierarchy.main_strict") · [The entry level of the scaled Horn matrix takes every value](lean/CopositiveHierarchy/Orbit.lean#L265 "CopositiveHierarchy.main_orbit") · [Strictness for every n ≥ 5](lean/CopositiveHierarchy/Main.lean#L21 "CopositiveHierarchy.main_all") · [The multiplier lemma](lean/CopositiveHierarchy/Orbit.lean#L102 "CopositiveHierarchy.eventually_isSumSq")

[Guide](GUIDE.pdf) · [Research note](copositive-hierarchy-strictness.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CopositiveHierarchy`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
