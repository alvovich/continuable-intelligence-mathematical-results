# Minimum loop length for prescribed unitary holonomy

O. Sönnerborn asked whether the isoholonomic length bound is tight when the ambient space has too few dimensions for the known attaining construction (*Physical Review A* **109**, 062433, §§IV.B and VI). [Source paper](https://doi.org/10.1103/PhysRevA.109.062433)

Fix an orthonormal $`n`$-frame $`E`$ in $`\mathbb C^N`$, write $`d=N-n\gt 0`$, and prescribe a gate $`\Gamma\in U(n)`$. List its eigenvalues different from $`1`$ as $`e^{-2\pi i q_j}`$ with $`0\lt q_1\le\cdots\le q_m\lt 1`$, counting multiplicities. Among horizontal lifts from $`E`$ to $`E\Gamma`$, the least squared length is

```math
\ell_{\min}^2=4\pi^2\left(
\sum_{j=1}^m q_j(1-q_j)
+\sum_{\substack{1\le i\lt j\le m\\i\equiv j\pmod d}}q_i(1-q_j)
\right).
```

The first sum gives the classical bound. The pair sum vanishes exactly when $`d\ge m`$. A smooth constant-speed lift attains the minimum, even when the pair sum is positive. For example, the gate $`-I_2`$ in $`\mathbb C^3`$ has minimum squared length $`3\pi^2`$.

## How the phase pairs enter the minimum

A horizontal lift is an orthonormal frame $`F(t)`$ with $`F^*F'=0`$. Its squared speed is the squared Hilbert–Schmidt norm of $`F'`$. Complete $`F`$ to a unitary path. In the moving frame the control has two off-diagonal blocks, and its energy is the integral of the squared speed. The endpoint constrains the gate on the initial subspace and leaves the complementary unitary free. Weak compactness for the controls and uniform convergence of the paths give an energy minimizer.

The endpoint multiplier has two cases. An abnormal multiplier singles out a nonzero subspace fixed pointwise by the gate. Removing it preserves energy, codimension and all nonidentity eigenphases. For a normal minimizer, the path is expressed through a Hermitian block matrix and its compression. Interlacing their eigenvalues puts the phases into at most $`d`$ chains. The trace-of-squares identity assigns each phase its classical cost and each pair in the same chain an additional cost $`\min(p,q)(1-\max(p,q))`$.

That pair cost equals the area of intervals in $`[0,1]`$ containing both phases. On each interval, the fewest within-chain pairs occur when its phases are distributed as evenly as possible among the chains. Assigning the sorted phases cyclically balances the counts on every interval at once. Conversely, explicit codimension-one blocks realize those chains. Their direct sum gives the displayed value.

## Formal scope

Lean establishes the attained minimum at fixed initial frame for differentiable lifts with continuously differentiable projection, including the exact threshold $`N\ge 2n-k`$ for $`k=\dim\ker(\Gamma-I)`$. At $`N=n`$ horizontality forces the identity gate. The note gives the smooth periodic attainment statement and the separate minimization over scalar representatives for projective holonomy. Its comparison with earlier Stiefel control constructions is documented in the formalization notes.

[Attained minimum for a prescribed gate in Lean](lean/Isoholonomic/Frames/ExactMinimum/ExactLengthLower.lean#L91)

[Guide](GUIDE.pdf) · [Research note](isoholonomic-exact-minimum.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
