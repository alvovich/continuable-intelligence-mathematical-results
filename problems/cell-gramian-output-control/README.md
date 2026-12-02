# Finite-amplitude output reachability on a fixed quantum-control grid

Yaegashi, Sato and Ohki study input allocation using a linearized response and Gramian-based channel weights in *Controllability-Based Input Allocation in Quantum Systems* (arXiv:2610.38415). This note asks how large a change in the measured outputs of the nonlinear Schrödinger evolution can be reached exactly when the channels, time grid and amplitude bounds are fixed. [Source paper](https://arxiv.org/html/2610.38415v1).

Let $`G_{\mathrm{cell}}\succeq wI`$ with $`w\gt 0`$ for the selected channels. The note computes an amplitude cap $`b_*`$ from the right inverse of the cell response and a quadratic remainder constant $`C`$ from the Hamiltonians, observables and time horizon. For every $`0\le r\le b_*`$ satisfying $`r-Cr^2/w\ge0`$, every output displacement of Euclidean norm at most $`r-Cr^2/w`$ is achieved by an admissible cellwise-constant control perturbation.

A three-qubit example exhibits two top-ranked channels whose joint action leaves one measured observable fixed, illustrating the distinction between a continuous allocation weight and reachability after channel selection.

## Proof outline

1. Work with a finite-dimensional system, Hermitian drift and control Hamiltonians, a unit initial state, and Hermitian terminal observables. Compare the perturbed and nominal propagators by variation of constants. After subtracting the endpoint derivative $`Jv`$, the change of expectations has a remainder bounded by $`C\lVert v\rVert_{L^2}^2`$.
2. In cell coordinates scaled by the square root of the cell length, let $`K`$ denote the derivative matrix. Its Gramian is $`KK^{\mathsf T}=G_{\mathrm{cell}}`$. The minimum-energy right inverse $`R=K^{\mathsf T}G_{\mathrm{cell}}^{-1}`$ satisfies $`\lVert Rz\rVert^2\le\lVert z\rVert^2/w`$. Bounding its individual physical cell amplitudes gives $`b_*`$. If $`F`$ denotes the nonlinear output displacement, the map $`z\mapsto y-(F(Rz)-z)`$ sends the closed ball of radius $`r`$ into itself whenever $`\lVert y\rVert\le r-Cr^2/w`$. A fixed point gives $`F(Rz)=y`$.
3. Averaging loses exactly the within-cell variance of the response kernels. For a channel kernel of Lipschitz constant $`L_j`$ on a cell of width $`h_I`$, its contribution to the operator-norm bound is at most $`L_j^2 h_I^3/12`$. A scalar affine kernel attains this coefficient. This gives a way to turn a continuous-time Gramian lower bound into a certified grid bound.

## Formal scope

Lean proves the ball inclusion for the actual Schrödinger dynamics, the variance bounds, and the explicit three-qubit example. For $`C\gt 0`$ the best radius delivered by this estimate uses $`r=\min\{b_*,w/(2C)\}`$. The source’s allocation criterion and its numerical experiments motivate the question. Applying the result to a particular experimental grid requires numerical bounds on its own cell averages and Gramian.

[Reachable output ball for fixed-cell controls in Lean](lean/QuantumOutputControl/FixedCellReachability.lean#L119) · [Exact within-cell variance identity](lean/QuantumOutputControl/MeshGramian.lean#L146)

[Guide](GUIDE.pdf) · [Research note](cell-gramian-output-control.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
