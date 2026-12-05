# When the Chebyshev center of two quadratic constraints is a limit of regularizers

We answer the two questions that the TruReTuring dossier on the Foucart–Liao regularization question lists as remaining, exactly as they were posed. For every observation map with orthonormal rows and no common kernel with the model map $`P`$, the Chebyshev center is a limit of regularizers for all data exactly when $`P`$ satisfies $`P^*P=\alpha\Pi`$ for an orthogonal projection $`\Pi`$. For an orthogonal projection $`P`$ and observation rows that are orthonormal up to scaling, the center always lies in the closure of the regularization path, though not always on the open path. Foucart and Liao ask "Is the Chebyshev center always obtained via regularization?" [Source paper, §5](https://arxiv.org/abs/2310.09677), and the dossier answers this negatively and poses the two remaining questions [Source dossier, item 5](https://github.com/the-omega-institute/trureturing/blob/86c20df725bffafd5a0138df2e3a343d52c6105c/Problems/foucart-liao-2024-chebyshev-center-regularization.md).

## Result

Let $`H`$ be a finite-dimensional real Hilbert space, $`P`$ a linear map on $`H`$ and $`\Lambda:H\to\mathbb R^m`$ linear. For data $`y`$ and tolerances $`\varepsilon,\eta\gt0`$ the feasible set is

```math
K=\{f\in H:\ \|Pf\|\le\varepsilon,\ \|y-\Lambda f\|\le\eta\},
```

and its Chebyshev center is the center of the smallest ball containing $`K`$. A regularizer is a minimizer of $`(1-\tau)\|Pf\|^2+\tau\|y-\Lambda f\|^2`$ for some $`0\lt\tau\lt1`$. Regularization recovers the center for $`(P,\Lambda)`$ if, for all $`y`$ and all $`\varepsilon,\eta\gt0`$ with $`K\ne\emptyset`$, the center exists and lies in the closure of the regularizers. A map $`T`$ is a scaled projection if $`T^*T=\alpha\Pi`$ with a real $`\alpha`$ and an orthogonal projection $`\Pi`$.

**Theorem 1.** Regularization recovers the center for $`(P,\Lambda)`$ for every $`m`$ and every $`\Lambda`$ with $`\Lambda\Lambda^*=\mathrm{Id}_m`$ and $`\ker P\cap\ker\Lambda=\{0\}`$ if and only if $`P`$ is a scaled projection. If $`P`$ is not a scaled projection, a counterexample exists with $`\eta=1`$.

**Theorem 2.** For a fixed linear $`\Lambda:H\to\mathbb R^m`$, regularization recovers the center for every orthogonal projection $`P`$ with $`\ker P\cap\ker\Lambda=\{0\}`$ if and only if $`\Lambda`$ is a scaled projection.

For a surjective $`\Lambda`$, being a scaled projection is the same as $`\Lambda\Lambda^*=\beta\,\mathrm{Id}`$. So Theorem 1 answers the first remaining question: with orthonormal rows the center is always a regularizer limit exactly for scaled projections $`P`$, and a $`P`$ that is not a projector but a multiple of one still works. Theorem 2 answers the second with "yes" for the closure of the path. On the line, $`P=\Lambda=\mathrm{Id}`$, $`y=1`$, $`\varepsilon=1`$, $`\eta=2`$ give $`K=[-1,1]`$ with center $`0`$, which minimizes the functional for no $`0\lt\tau\lt1`$, so the open path alone does not suffice. In the negative direction the tolerances can be made equal by rescaling $`P`$.

## How the proof works

- **Exchange and scaling.** Writing $`f=w-g`$ with $`\Lambda w=y`$ swaps the roles of $`P`$ and $`\Lambda`$ and replaces $`\tau`$ by $`1-\tau`$. Multiplying $`\Lambda`$, $`y`$ and $`\eta`$ by $`t\gt0`$ changes neither $`K`$ nor the regularizers.
- **Centers.** A nonempty set has at most one Chebyshev center (parallelogram identity), a bounded one has one, and $`K`$ is bounded exactly when $`\ker P\cap\ker\Lambda=\{0\}`$. If two points of $`K`$ are the ends of a diameter of a ball containing $`K`$, its center is the Chebyshev center.
- **Positive half.** For $`P^*P=\alpha\Pi_V`$ and $`\Lambda^*\Lambda=\beta\Pi_U`$, split $`z=\beta^{-1}\Lambda^*y`$ as $`g+k+k'`$ with $`g\in V\cap U`$, $`k\perp V`$, $`k'\perp U`$. In coordinates $`f=k+sg+h`$ both constraints depend on $`s`$ and $`h`$ separately, $`K`$ is symmetric under reflection in the line $`k+\mathbb Rg`$, and the center is $`k+sg`$ with $`0\le s\le1`$. Every $`k+tg`$, $`0\lt t\lt1`$, is a regularizer, so the center lies in the closure.
- **Negative half.** If $`T^*T`$ has two eigenvalues $`0\lt\lambda\lt\mu`$, an explicit slab-shaped feasible set built in the plane of the two eigenvectors has its center $`m`$ at the midpoint of a diameter with $`\langle Tm,Tv\rangle\ne0`$, where $`v`$ spans $`\ker\Lambda`$. Every regularizer $`c`$ is stationary along $`v`$, so $`\langle Pc,Pv\rangle=0`$, a closed condition that the center violates.

In $`\mathbb R^2`$ take $`P=\tfrac3{10}\begin{pmatrix}1&0\\-1&1\end{pmatrix}`$, $`\Lambda=(1\ \ 0)`$, $`y=1`$ and $`\varepsilon=\eta=1`$. The feasible set is $`s^2+(t-s)^2\le100/9`$, $`0\le s\le2`$. Its Chebyshev center is $`(1,\tfrac23)`$, with radius $`\sqrt{17}`$ and diameter ends $`(2,\tfrac{14}3)`$ and $`(0,-\tfrac{10}3)`$. The regularizers are the points $`(\tau,\tau)`$, $`0\lt\tau\lt1`$, so the center is not in their closure.

## Formal verification

Lean proves both theorems as equivalences, and every proposition and lemma of the argument. It also checks the line example, the plane example and the exchange applied to the example of the dossier, whose center becomes $`(7/5,1/5)`$. Outside Lean are the quotations of the questions and a remark on the literature: by Theorems 7 and 8 of Foucart and Liao (arXiv:2111.02601), with the exchange and the scaling, the positive half of Theorem 2 gives no new answer to the second question, only a different proof. The first "no" also follows from the dossier's own example by the exchange. The two necessity halves were not found in a search of 24 November 2026.

[Fixed model map: recovery exactly for scaled projections](lean/ChebyshevRegularization/Main.lean#L228 "ChebyshevRegularization.main") · [Fixed observation map: recovery exactly for scaled projections](lean/ChebyshevRegularization/Main.lean#L255 "ChebyshevRegularization.observation_main") · [Scaled projections recover the center](lean/ChebyshevRegularization/Positive.lean#L242 "ChebyshevRegularization.recovers_of_scaled") · [Plane example: center off the regularization path](lean/ChebyshevRegularization/Sanity.lean#L301 "ChebyshevRegularization.plane_not_mem")

[Guide](GUIDE.pdf) · [Research note](chebyshev-center-regularization.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ChebyshevRegularization`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
