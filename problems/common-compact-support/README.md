# Common compact support for local operator moments

Let $`(T_n)_{n\ge 0}`$ be bounded self-adjoint operators on a complex Hilbert space $`H`$. Suppose each $`x\in H`$ has a finite positive measure $`\mu_x`$ on $`\mathbb R`$ with moments $`\langle T_n x,x\rangle`$. If a nonmeagre subset of vectors admits compactly supported representing measures, then a single $`R\gt 0`$ bounds the support of **every** representing measure of **every** vector by $`[-R,R]`$. Lean proves the uniform support bound by first obtaining a uniform exponential bound on the even moments.

Curto, Ech-charyfy, El Azhar and Zerouali asked whether compact supports for individual vectors give a compactly supported operator-valued measure in the separable case, in *The local operator moment problem on* $`\mathbb R`$ (2025), Remark 3.4(3). On a separable $`H`$, the note applies their Theorem 3.3 to the common interval and obtains such a positive operator-valued representing measure.

## How a common radius follows

1. For each $`n`$, the even moment $`q_n(x)=\langle T_{2n}x,x\rangle`$ is a nonnegative continuous quadratic form. Compact support at an individual vector bounds all its even moments exponentially. Consequently the closed sets $`A_m=\{x:q_n(x)\le m^{2n+1}\text{ for every }n\}`$, for positive integers $`m`$, cover the nonmeagre set of vectors in the hypothesis.
2. Some $`A_m`$ has interior, so it contains a ball $`B(x_0,r)`$. Apply the parallelogram identity at $`x_0+y`$ and $`x_0-y`$ for $`\lVert y\rVert\lt r`$. Nonnegativity of $`q_n(x_0)`$ bounds $`q_n(y)`$ by $`m^{2n+1}`$. Homogeneity now gives $`q_n(x)\le(4m/r^2)\lVert x\rVert^2 m^{2n}`$ for every vector, with constants independent of $`n`$.
3. Fix $`s\gt m`$. For any representing measure of $`x`$, its mass on $`\{|t|\gt s\}`$ is bounded by $`(4m/r^2)\lVert x\rVert^2(m/s)^{2n}`$. Sending $`n`$ to infinity and then taking $`s`$ arbitrarily close to $`m`$ gives the common support interval. This last argument uses only the diagonal moments, so it applies even if a different representing measure is chosen.

## Formal scope

The Lean project verifies the even-moment bound, the tail estimate and both quantifiers over vectors and their representing measures. The scalar theorem applies on arbitrary complex Hilbert spaces. Separability enters the note at the final application of the published operator-valued representation theorem.

[Source paper](https://doi.org/10.1007/s11785-024-01649-4)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](common-compact-support.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Uniform scalar support theorem in Lean](lean/CommonMomentSupport.lean#L278)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
