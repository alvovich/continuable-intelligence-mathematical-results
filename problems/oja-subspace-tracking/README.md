# Tracking a moving dominant subspace by Oja’s flow

K. Ohki’s frame-tracking theorem assumes a constant eigenframe Gram matrix (arXiv:2607.29034v1, §3). This note treats tracking of the leading $`r`$-dimensional subspace when the Gram matrix can vary. [Source paper](https://arxiv.org/abs/2607.29034v1)

Suppose a continuous complex matrix has an invertible $`C^1`$ eigenframe $`\Psi`$ with uniformly bounded frame, inverse and derivative, and a uniform real-part spectral gap $`g\gt 0`$. In leading/trailing block coordinates for $`K=\Psi^{-1}\Psi'`$, let $`b`$ bound $`\lVert K_{21}\rVert_F`$ and $`k`$ bound the other three block norms. Choose a graph radius $`R\gt 0`$ and a flow parameter $`\varepsilon\gt 0`$ with $`\mu=g/\varepsilon-k(2+R)\gt 0`$ and $`b\lt \mu R`$.

If the initial orthonormal frame spans a graph with $`\lVert Z_0\rVert_F\le R`$ in these coordinates, the trajectory stays a graph on the whole half-line. For $`s=t-t_0`$ it satisfies

```math
\lVert Z(t)\rVert_F\le e^{-\mu s}\lVert Z_0\rVert_F+
\frac b\mu(1-e^{-\mu s}).
```

Multiplying this bound by the uniform condition number of $`\Psi`$ bounds the sine of the largest angle to the leading subspace. Lean verifies global existence and the tracking estimate. The note supplies the uniqueness argument.

## Why the graph chart persists

The Oja equation is $`\varepsilon U'=(I-UU^*)AU`$. An invertible right factor turns its solution into a linear evolution with the same column space. Conjugate that linear evolution by $`\Psi(t)`$ and split it into leading and trailing blocks. The top and bottom diagonal blocks contain $`\Lambda_+/\varepsilon`$ and $`\Lambda_-/\varepsilon`$, while the moving frame contributes $`-K`$. Where the top block is invertible, the bottom block times its inverse is the graph coordinate $`Z`$.

Instead of assuming that this inverse stays available, solve the graph Riccati equation from $`Z_0`$. The diagonal part of the derivative of $`\lVert Z\rVert_F^2`$ contributes at most $`-2(g/\varepsilon)\lVert Z\rVert_F^2`$. The remaining terms have norm at most $`b+2k\lVert Z\rVert_F+k\lVert Z\rVert_F^2`$. On the sphere $`\lVert Z\rVert_F=R`$, the derivative is at most $`2R(b-\mu R)\lt 0`$. This excludes a first exit and allows continuation on the full half-line.

Inside the ball a scalar comparison gives the displayed exponential bound. Applying it first to $`\sqrt{\lVert Z\rVert_F^2+\delta^2}`$ and then sending $`\delta`$ to zero handles exact alignment as well. Finally, reconstruct the leading linear block and solve its inverse equation. Uniqueness of the resulting linear evolution identifies the reconstructed graph with the original moving subspace.

## Formal scope

The code checks the global trajectory, chart reconstruction, invariant radius and physical principal-angle estimate. With exact initial alignment the angle sine is at most $`\kappa b/\mu`$, of order $`\varepsilon`$ for fixed frame bounds and gap, where $`\kappa=\sup_t\|\Psi(t)\|_{\rm op}\|\Psi(t)^{-1}\|_{\rm op}`$. The conclusion controls the column space, allowing rotations of the frame within that space. The note explains uniqueness for the Oja initial-value problem and illustrates the role of eigenframe conditioning with nonnormal examples.

[Uniform tracking theorem in Lean](lean/OjaSubspaceTracking/UniformTracking.lean#L106)

[Guide](GUIDE.pdf) · [Research note](oja-subspace-tracking.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
