# The projector set of four-dimensional space is covered by eleven sets of smaller diameter

We settle the case of the upper bound, for one set, of the question that OpenAI leave open about their counterexample to Borsuk's covering assertion: the set $`X`$ of rank-one orthogonal projectors of $`\mathbb R^4`$, with the Frobenius distance, has diameter $`\sqrt2`$ and is covered by eleven explicit subsets, each of diameter strictly smaller than $`\sqrt2`$. OpenAI prove that ten such subsets do not suffice, so that Borsuk's assertion fails in dimension nine, and write: "The theorem does not determine the smallest dimension in which it fails or the exact value of $`b(X)`$." [Source paper, §1](https://github.com/openai/math/tree/main/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026). Our theorem is only the upper bound $`b(X)\le11`$ for this one set; with their lower bound (read, not checked in Lean) it gives $`b(X)=11`$, a combination argued in the note, and the smallest dimension in which Borsuk's assertion fails is the next question. The value eleven had been reported numerically in two public repositories and certified before this note by a computer-assisted exact computation ([erdosproblemaday.com, day entry 505, closed 20 October 2026](https://erdosproblemaday.com/day/505-openai-borsuk-fails-in-dimension-nine-refereed)); our cells are given by explicit inequalities and the bound is checked in Lean.

## Result

For a unit vector $`u\in\mathbb R^4`$ write $`P_u=uu^{\mathsf T}`$, and let $`X=\{P_u:\|u\|=1\}`$ with the distance $`\|A-B\|_F`$, $`\|A\|_F^2=\sum_{i,j}a_{ij}^2`$. For a bounded set $`Y`$ of positive diameter, $`b(Y)`$ is the least number of subsets of $`Y`$, each of diameter strictly smaller than $`\mathop{\mathrm{diam}}\nolimits Y`$, that cover $`Y`$.

**Theorem 1.** $`\mathop{\mathrm{diam}}\nolimits X=\sqrt2`$, and $`X`$ is covered by eleven of its subsets, each of diameter strictly smaller than $`\sqrt2`$.

The eleven sets are the images under $`u\mapsto P_u`$ of explicit compact cells of unit vectors $`u=(t,x_1,x_2,x_3)`$, chosen by the largest of the three forms

```math
F_0=\tfrac{19}{10}|t|,\qquad F_1=|t|+\tfrac85\max_i|x_i|,\qquad F_2=|x_1|+|x_2|+|x_3| :
```

one polar cell ($`t\ge0`$, $`|x_i|\le\frac9{16}t`$), six side cells $`E_{i,\pm}`$ around the coordinate directions $`\pm x_i`$, and four corner cells $`N_{\beta,\gamma}`$ around the directions $`(0,1,\beta,\gamma)`$.

## How the proof works

- **Distances.** For unit vectors $`\|P_u-P_v\|_F^2=2-2\langle u,v\rangle^2`$ (Lemma 2.1 of the source). So $`\mathop{\mathrm{diam}}\nolimits X=\sqrt2`$, attained exactly at orthogonal lines.
- **Compact cells of acute pairs.** If a compact set $`S`$ of unit vectors has $`\langle u,v\rangle\gt0`$ for all $`u,v\in S`$, the minimum $`c\gt0`$ of the inner product gives $`\mathop{\mathrm{diam}}\nolimits \{P_u:u\in S\}\le\sqrt{2-2c^2}\lt\sqrt2`$.
- **Covering.** Since $`P_{-u}=P_u`$, it suffices that one of $`u,-u`$ lies in a cell: if $`F_2`$ is not the largest form, flip to $`t\ge0`$ and land in the polar cell or a side cell; otherwise flip to $`x_1\ge0`$ and land in a corner cell.
- **No two orthogonal vectors in one cell.** Three inequalities do this. In the polar cell $`tt'+\sum x_ix_i'\ge(1-3\cdot\frac{81}{256})tt'\gt0`$. In a side cell, an algebraic identity writes the needed surplus as a sum of nonnegative terms plus $`\frac4{25}pq`$. In a corner cell, with $`M=x+y+z`$, multiplying each of the three defining inequalities by its counterpart for the second vector, adding, and using $`M\ge\frac{15}7|t|`$ (the sum of the three) gives $`\frac{64}{25}(\langle x,x'\rangle-|t||t'|)\ge\frac15MM'+\frac{11}{25}|t||t'|\gt0`$.

Along the arc $`(\cos\theta,\sin\theta,0,0)`$ from the pole to $`e_1`$, the polar cell holds while $`\frac85\sin\theta\le\frac9{10}\cos\theta`$, that is up to $`\tan\theta=9/16`$ ($`\theta\approx29.4^\circ`$), and the side cell $`E_{1,+}`$ from there on. Along the vectors proportional to $`(0,1,s,s)`$, the side cell $`E_{1,+}`$ holds for $`s\le0.3`$ and the corner cell $`N_{+,+}`$ for $`s\ge0.3`$, where $`1+2s=1.6`$. The orthogonal pair $`e_0,e_1`$, at distance $`\sqrt2`$, lies in different cells.

## Formal verification

Lean proves Theorem 1 as stated: the diameter of the projector set is $`\sqrt2`$, and eleven of its subsets of strictly smaller diameter cover it; it also proves the distance formula, the diameter bound for compact acute cells, the covering lemma, the three inequalities and the positivity of inner products in each cell. The definitions of the projectors and of the set are copied from the comparator file of the source repository (openai/math, commit f5702854, Apache License 2.0), and the shape of the cover condition follows it.

Outside Lean, cited: the lower bound $`b(X)\ge11`$ (Theorem 1.1 of the source, OpenAI, 23 September 2026; its authors provide their own Lean formalization, which is not rebuilt here); the numerical covers of the two repositories ([supsup/new_math_review](https://github.com/supsup/new_math_review/blob/f3885d583ce00e5b188ecd89e45a9265fdf8d7e4/possible_further_findings.md), 9 October 2026, commit f3885d58, and [acprk/openai-math-followups](https://github.com/acprk/openai-math-followups/blob/884a363738c1c91d1232698e6c35091ac023c34c/results/03-borsuk.md), 10 October 2026, commit 884a3637), with their own sentences that the covers are numerical and not certified; the earlier exact certificate of erdosproblemaday.com and its SAT check of the finite obstruction of Theorem 1.1 ([verification bundle](https://github.com/pw/erdosproblemaday-verification/tree/fc14c82ce5ab/505/borsuk-nine-refereed), commit fc14c82); and the comment of G. Damásdi on [G. Kalai's blog post of 21 October 2026](https://gilkalai.wordpress.com/2026/10/21/progress-on-borsuks-problem-and-answer-to-tyi-60/), which reports that ChatGPT showed every finite subset of $`X`$ to be $`8`$-colourable and gives the argument: the coordinate hyperplanes, chosen to avoid the finite set, cut $`S^3`$ into $`16`$ regions, and opposite regions get the same of $`8`$ colours. By the distance formula a finite subset of $`X`$ has diameter less than $`\sqrt2`$ exactly when it has no two orthogonal lines, so this covers every finite subset of $`X`$ by eight sets of smaller diameter. Cited, not read: the finite counterexample in dimension 63 of Grinsztajn (as reported in the OpenAI paper) and Walkup's bound on triangulations of real projective three-space (as quoted by the OpenAI paper). Argued in the note: the value $`b(X)=11`$, from Theorem 1 and the lower bound. Reading of the source: neither repository gives a proof, and our cells are not taken from them.

[Eleven sets of smaller diameter cover the projector set](lean/BorsukEleven/Main.lean#L474 "BorsukEleven.main") · [The distance formula](lean/BorsukEleven/Main.lean#L34 "BorsukEleven.dist_projector_sq") · [Inner products are positive in each cell](lean/BorsukEleven/Main.lean#L293 "BorsukEleven.inner_pos_of_mem") · [Every line meets a cell](lean/BorsukEleven/Main.lean#L424 "BorsukEleven.exists_mem")

[Guide](GUIDE.pdf) · [Research note](borsuk-projectors-eleven.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BorsukEleven`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
