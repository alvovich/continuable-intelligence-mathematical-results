# The smallest Chebyshev ratios of harmonic cubic forms in dimensions three and four

We prove Conjecture 6.8 of V. Tkachev exactly as he posed it: the smallest ratio of the squared maximum on the unit sphere to the mean square of a nonzero harmonic cubic form is $`35/9`$ on $`\mathbb R^3`$, attained exactly on the orbit of $`x_1x_2x_3`$, and $`32/9`$ on $`\mathbb R^4`$, attained exactly on the orbit of the Lawson cubic, the orbits being taken under orthogonal maps and scaling. Tkachev states: "$`\kappa_3=\frac{35}9`$ and $`\kappa_4=\frac{32}9`$, and the minimum in (1.3) is attained exactly on the $`O(n)`$-orbits (up to scale) of $`x_1x_2x_3`$ (Pol(1,2)) and of the Lawson cubic (Pol(2,2)), respectively", and his Problem 11.2 asks to prove it. [Source paper, Conjecture 6.8 and Problem 11.2](https://arxiv.org/abs/2610.13532v1)

## Result

Let $`\mathcal H_3(\mathbb R^n)`$ be the space of harmonic cubic forms on $`\mathbb R^n`$ (homogeneous cubic polynomials with zero Laplacian) and $`\sigma`$ the normalized surface measure on $`S^{n-1}`$. For $`0\ne p\in\mathcal H_3(\mathbb R^n)`$ put

```math
R(p)=\frac{\lVert p\rVert_\infty^2}{\lVert p\rVert_2^2},\qquad \lVert p\rVert_\infty=\max_{x\in S^{n-1}}|p(x)|,\qquad \lVert p\rVert_2^2=\int_{S^{n-1}}p^2\,d\sigma ,
```

and let $`\kappa_n`$ be the least value of $`R`$. The Lawson cubic is taken in the form $`\ell(x)=(x_1^2-x_2^2)x_3-2x_1x_2x_4=\mathrm{Re}(z^2o)`$ with $`z=x_1+ix_2`$, $`o=x_3+ix_4`$; it is twice Tkachev's form after a permutation and a sign change of the coordinates.

**Theorem 1.**

1. $`\kappa_3=35/9`$, and a nonzero harmonic cubic form $`p`$ on $`\mathbb R^3`$ has $`R(p)=35/9`$ if and only if $`p(x)=c\,q(Ax)`$ with $`c\ne0`$, a linear isometry $`A`$ and $`q=x_1x_2x_3`$.
2. $`\kappa_4=32/9`$, and a nonzero harmonic cubic form $`p`$ on $`\mathbb R^4`$ has $`R(p)=32/9`$ if and only if $`p(x)=c\,\ell(Ax)`$ with $`c\ne0`$ and a linear isometry $`A`$.

The values are attained: $`x_1x_2x_3`$ has maximum square $`1/27`$ and mean square $`1/105`$ on $`S^2`$, and $`\ell`$ has maximum square $`4/27`$ and mean square $`1/24`$ on $`S^3`$. The first part is also the subject of a separate result of this collection, on the three-variable case alone; its proof is included here because the second part uses it.

## How the proof works

- **Dimension three.** Put a maximum of $`|p|`$ at the pole and normalize it to $`1`$. The form is then fixed by two amplitudes $`b,c\ge0`$ and two phases, and its mean square is $`(15+36b^2+24c^2)/105`$, computed through Gaussian moments. On each meridian the form is a binary cubic $`x^3-3qxs^2+rs^3`$ bounded by $`1`$, which forces $`r^2\le(1-q)^2(1+2q)`$; evaluated on suitable meridians this gives $`3b^2+2c^2\le1`$ with equality only for $`b=0`$, $`c^2=\tfrac12`$. So $`R(p)\ge105/27=35/9`$, and the equality case is $`3\sqrt3\,x_1x_2x_3`$ in rotated coordinates.
- **Dimension four, the fork.** Normalize $`\lVert p\rVert_\infty=1`$, put $`V(p)=32\lVert p\rVert_2^2`$; the claim is $`V(p)\le9`$. At a maximum, $`p=x_1^3+x_1(\alpha x_2^2+\beta x_3^2+\gamma x_4^2)+r(x_2,x_3,x_4)`$ with $`\alpha+\beta+\gamma=-3`$ and $`-3\le\alpha\le\beta\le\gamma\le\tfrac32`$, and the three-dimensional theorem applied to $`r`$ gives $`V(p)\le\tfrac{11}2+\tfrac13(\alpha^2+\beta^2+\gamma^2)`$. So $`V(p)\ge9`$ forces $`\alpha^2+\beta^2+\gamma^2\ge\tfrac{21}2`$.
- **A circle of maxima.** In the coordinates $`z=\sqrt{3/2}(x_1+ix_2)`$, $`o=\sqrt3(x_3+ix_4)`$ the eight points $`P_j=(e^{i\pi j/4},e^{-i\pi j/2})`$ lie on a circle of maxima of $`\mathrm{Re}(z^2o)`$. The mean $`\mathrm{ov}(A)`$ of $`p`$ over their images under an isometry $`A`$ is at least $`\tfrac12`$ for a suitable $`A`$, by an explicit pair of isometries in which the contribution of $`r`$ cancels.
- **A normal form at the best circle.** At an isometry maximizing $`\mathrm{ov}`$, with $`w=\mathrm{ov}(A)\in[\tfrac12,1]`$, the form is $`w\,\mathrm{Re}(z^2o)`$ plus an explicit five-parameter family with complex coefficients $`c_2,\dots,c_6`$, and $`V(p)=9w^2+12|c_2|^2+\tfrac{54}7|c_3|^2+9|c_4|^2+18|c_5|^2+108|c_6|^2`$.
- **Linear inequalities and their products.** The bound $`p\le1`$ at chosen points of the sphere and the maximality of $`w`$ under chosen isometries give "rows", linear inequalities in the $`c_k`$ valid after every turn $`c_k\mapsto c_ku^k`$, $`|u|=1`$. Averaging products of two rows over the roots of unity of order $`f\in\{4,5,6\}`$ gives quadratic inequalities.
- **Eight cells.** For $`w`$ in eight intervals, with a condition on $`c_5`$ in seven of them, the difference between the bound of the cell and $`V(p)`$ is a nonnegative combination of such products, of squares and of a constant; the rows and products of each cell are listed in the note, and the multipliers are found by exact rational linear arithmetic inside the Lean proof. The cells with $`w<\tfrac34`$ give $`V(p)\le9-\tfrac1{25}`$; the last cell gives $`V(p)\le9`$ with equality only for $`w=1`$ and all $`c_k=0`$, that is, for the Lawson cubic.

For the Lawson cubic itself, the inequality of the means gives $`\ell^2\le|z|^4|o|^2\le\tfrac4{27}`$ on the sphere, with equality at $`|z|^2=\tfrac23`$, $`|o|^2=\tfrac13`$, and $`R(\ell)=\tfrac{4/27}{1/24}=\tfrac{32}9`$.

## Formal verification

Lean proves Theorem 1 as stated: for $`n=3`$ and $`n=4`$, the number $`35/9`$, respectively $`32/9`$, is the least Chebyshev ratio of a nonzero harmonic cubic form, with the supremum norm on the unit sphere of Euclidean space and the mean of $`p^2`$ for the surface measure, and a nonzero harmonic cubic form attains it exactly when it is $`c\,q(Ax)`$ with $`c\ne0`$ and a linear isometry $`A`$. Every lemma of the note is proved in Lean, including the eight cells, whose rows and products are data and whose multipliers the tactic `linarith` finds; the kernel checks the resulting identities. The dimension-three part reuses Lean code copied from the three-variable result of this collection. Outside Lean are the remarks on the literature: Tkachev's value $`\kappa_5=3`$ for Cartan's cubic, the strict local minimality of both forms (his Theorem E), the bound $`\kappa_3\ge5/2`$ (his Proposition 6.5, from Agrachev, Kozhasov and Uschmajew, whose paper is cited, not read), the normal form at a maximum and the boundary of the admissible set for octupolar potentials (Chen, Qi and Virga, after Gaeta and Virga, cited, not read), and the reading that the circle of the points $`P_j`$ is Tkachev's idempotent circle. No proof of either equality was found in the recorded search.

[Both smallest ratios and their minimizers](lean/HarmonicCubicFour/Main.lean#L78 "HarmonicCubicFour.main") · [Dimension four: the Lawson cubic](lean/HarmonicCubicFour/Main.lean#L39 "HarmonicCubicFour.four") · [Dimension three: the product x₁x₂x₃](lean/HarmonicCubicFour/Three.lean#L293 "HarmonicCubicFour.three") · [The last cell, with equality only at the Lawson cubic](lean/HarmonicCubicFour/CellH.lean#L14 "HarmonicCubicFour.cell_h")

[Guide](GUIDE.pdf) · [Research note](harmonic-cubic-chebyshev-four.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicCubicFour`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
