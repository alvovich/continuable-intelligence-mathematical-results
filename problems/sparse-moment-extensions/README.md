# Sparse homogeneous moment extensions

Goel, Hess and Kuhlmann ask how duals of their intermediate cones of forms relate to sparse homogeneous moments. Fix a lexicographic cutoff and restrict to the span of the retained monomial products. Write $`M_i`$ for the data represented there by positive measures with integrable retained products, and $`E_i`$ for the data extending to the dual intermediate cone $`C_i^*`$.

For every cutoff and degree under consideration, $`M_i\subseteq E_i`$ and $`\overline{M_i}=\overline{E_i}`$. If the retained monomials have no common zero on the unit sphere, then $`M_i=E_i`$. The note gives an independent proof of the known closure identity.

Two examples distinguish strict inclusion from failure of closedness. For ternary octics at level seven the proof constructs a functional with rational retained values in $`E_7\setminus M_7`$. For ternary sextics at level four it gives a boundary limit proving that both $`M_4`$ and $`E_4`$ fail to be closed.

## Restriction of dual cones

Let $`P`$ be the cone of nonnegative forms of degree $`2d`$, $`S_i`$ the span of retained degree-$`d`$ monomial products, and $`r_i`$ restriction to $`S_i`$. Then $`M_i=r_i(P^*)`$ and $`E_i=r_i(C_i^*)`$. Positive measures need only integrate the retained products. Finite atomic representations and homogeneity allow the nonzero atoms to be moved to the unit sphere with rescaled masses.

For either full cone $`K`$, testing a restricted functional identifies its polar with $`K\cap S_i`$. Thus the equality $`C_i\cap S_i=P\cap S_i`$ gives the closure identity by dualizing again. The proof of that section equality establishes density of real parametrized points in the real projective prefix variety. On each exposed face, the lattice of exponent differences is a direct summand of the ambient integer lattice. This allows the coordinate ratios on the face to extend to multiplicative parameters and realizes the boundary point as a limit. When the retained squares have sum bounded below by $`\delta\gt 0`$ on the sphere, a functional $`L`$ bounds the total representing mass by $`L(h)/\delta`$, where $`h`$ is that sum. This compactness gives closedness and hence equality.

## Two boundary examples

At octic level seven the retained space is $`x^2`$ times the ternary sextics. The proposed functional vanishes on $`x^2F`$ for the nonnegative Robinson sextic $`F`$. A positive representing measure would then make $`x^2[y(y^2-x^2)]^2`$ integrate to zero. The specified value is two. A separate rational rank-one decomposition of the completed moment matrix supplies its extension to $`C_7^*`$.

At sextic level four, atoms at $`(t,0,1)`$ with masses $`t^{-2}`$ converge in restricted moments. The limiting matrix retains a single diagonal one. Repeated monomial identities and zero rows in any positive semidefinite completion force that same entry to be zero. Lean checks the two witnesses, the real-density argument and the general restriction theorem. These examples concern the indicated cutoffs and do not classify all strict inclusions. [Goel, Hess and Kuhlmann, §3.2](https://arxiv.org/abs/2411.06468)

[Guide](GUIDE.pdf) · [Research note](sparse-moment-extensions.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Sparse moment extension theorem](lean/SparseMomentExtension/ExactExtension.lean#L16).

The default build target is `SparseMomentExtension`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
