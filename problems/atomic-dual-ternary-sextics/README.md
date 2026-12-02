# Atomic dual certificates for ternary sextics

Goel, Hess and Kuhlmann ask for a moment description of the dual cones in their hierarchy of cones of forms (arXiv:2411.06468, §3.2). This package treats level $`C_4`$ for homogeneous sextics in three variables. [Source paper](https://arxiv.org/abs/2411.06468).

For a sextic functional $`L`$, let $`M(L)`$ be its moment matrix in the ten cubic monomials. Six explicit polynomial equations describe the real projective locus at this level. If $`W`$ is its set of real unit representatives, then

```math
L\in C_4^\vee
\quad\Longleftrightarrow\quad
M(L)=\sum_{i=1}^{46} w_i p_i p_i^{\mathsf T},
\qquad w_i\ge 0,\quad p_i\in W .
```

The criterion gives a finite decision procedure for rational or real-algebraic moments. Nine explicit atoms certify a rational functional in the dual that takes a negative value on the nonnegative Motzkin form. Such a functional has no positive representing measure on the original sphere.

## Proof outline

1. Parameterize the lifting by the first seven cubic monomials and three free tail coordinates. On the chart $`p_0\ne0`$, reconstruct the parameters from $`p_0,p_1,p_2`$. On the boundary $`p_0=0`$, the equations force four further coordinates to vanish and explicit parametrized paths approach the remaining points. This identifies the locus, including points lost by working only on the open chart.
2. If $`m`$ is the vector of cubic monomials, the Gram map sends a symmetric matrix $`A`$ to $`m^{\mathsf T}Am`$. Applying $`L`$ gives $`\mathop{\mathrm{tr}}\nolimits(A M(L))`$. The matrices $`pp^{\mathsf T}`$ for $`p\in W`$ are positive, compactly parametrized, and have trace one, so their conic hull is closed. Dualizing twice identifies this hull with the admissible moment matrices.
3. Products with zero, one and two tail factors span spaces of dimensions $`19`$, $`21`$ and $`6`$. Conic Carathéodory gives the resulting bound of $`46`$ atoms. An explicit sum of nine atoms respects every repeated-monomial identity and yields the Motzkin value $`-44107/238026752`$. Integration against a positive measure on the original sphere would make this value nonnegative.

## Formal scope

Lean checks the locus as a set, the span dimension, the atomic equivalence, the algebraic decision procedure and the rational separator. The description of the defining ideal as a substitution kernel with binomial generators is argued in the note. Earlier literature already excludes the Motzkin form from this level. The nine atoms give a positive certificate on the intermediate locus and exhibit the failure of representation on the original sphere. The proof applies to this one level of the hierarchy.

[Atomic dual criterion and separating functional in Lean](lean/ToricDualSextics/ExactSextic.lean#L178) · [Failure of a positive representing measure](lean/ToricDualSextics/ExactSextic.lean#L137)

[Guide](GUIDE.pdf) · [Research note](atomic-dual-ternary-sextics.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
