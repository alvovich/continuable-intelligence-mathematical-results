# Approximate invertible dilations of contractive Hilbert evolution families

Let $`T(t,s)`$ be a jointly strongly continuous contractive evolution family on a real or complex Hilbert space $`H`$, with $`s\le t`$ in a compact interval $`I`$. There is a single Hilbert space $`F`$, strongly continuous isometries $`J(s):H\to F`$, and contractions $`Q_n(t):F\to H`$, norm continuous in $`t`$, such that for each $`x\in H`$,

```math
\lim_{n\to\infty}\sup_{s\le t\,;\ s,t\in I}\lVert Q_n(t)J(s)x-T(t,s)x\rVert=0.
```

This answers the contractive Hilbert-space case of van Neerven and Veraar’s question on approximate invertible dilations (2020, Question 6.2). The distinction between approximation and exactness matters even here. The note constructs a contractive evolution on $`L^2(\mathbb R)`$ with no exact factorization through a reflexive Banach space with strongly continuous factors. It also proves exact factorization through the continuous path space when the geometry of the intermediate space is unrestricted.

## Construction of the common Hilbert space

1. Write $`I=[0,b]`$. Reflect the evolution across the diagonal to form a Hermitian kernel $`K`$, setting $`K(t,s)=T(t,s)`$ for $`s\le t`$ and $`K(t,s)=T(s,t)^*`$ otherwise. On a finite ordered list of times, the cocycle law reduces positivity of the block Gram matrix to positivity for the preceding list and the inequality $`\lVert T(t_{i+1},t_i)^*x\rVert\le\lVert x\rVert`$.
2. Take the direct sum of copies of $`H`$ indexed by times, quotient by the null space of this Gram form, and complete. The coordinate maps into the resulting $`F`$ satisfy $`J(t)^*J(s)=K(t,s)`$. The identity diagonal makes $`J(s)`$ isometric, and the squared distance between $`J(t)x`$ and $`J(s)x`$ yields strong continuity.
3. A forward partition of unity averages finitely many $`J(r)^*`$ at times $`r\ge t`$ close to $`t`$. This gives norm-continuous contractions $`Q_n(t)`$. Applied to $`J(s)x`$, the average becomes a convex combination of $`T(r,s)x`$. Uniform continuity on the compact time triangle gives exactly the vectorwise uniform error bound above.

## Formal scope

Lean proves both factorizations and constructs the example excluding exact reflexive factorization. The exact path construction takes $`J(s)x`$ to the path $`r\mapsto T(\max(r,s),s)x`$ and uses evaluation at $`t`$ for $`Q(t)`$; it only needs the identity diagonal, continuity and contractivity. The obstruction uses translated vectors of fixed norm on $`L^2(\mathbb R)`$ that converge weakly to zero. Reflexivity of a putative exact intermediate space and continuity of its outputs would force them to converge in norm.

[Source question](https://doi.org/10.1098/rsta.2019.0622)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](evolution-dilations.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Uniform strong approximation theorem in Lean](lean/EvolutionDilation/Approximate.lean#L148)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
