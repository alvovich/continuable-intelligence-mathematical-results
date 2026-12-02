# Nearest-neighbor projection for the competitive spectral radius

Akian, Gaubert, Marchesini and Morris ask whether their numerical scheme for competitive spectral radii can avoid full interpolation. In the projected game studied here, Min and Max choose matrices in succession. Each round keeps the true log gain and rounds the normalized successor to its nearest grid point.

Take finite action sets and interior-preserving transitions on a proper cone with a compact invariant normalized section $`X`$ in the interior. Let $`X_h`$ be a Hilbert-metric $`h`$-net, $`G`$ the projected game operator, and $`\rho`$ the logarithm of the original competitive spectral radius. If $`v`$ is the directed Funk-Lipschitz additive eigenfunction furnished by the theorem, then, for every $`n\ge 1`$ and $`x\in X_h`$,

```math
\left|G^n 0(x)/n-\rho\right|\le h+\frac{\max_{X_h} v-\min_{X_h}v}{n}.
```

The right-hand side is bounded by $`h+\mathop{\mathrm{diam}}\nolimits_{\mathrm{Hil}}(X)/n`$. An explicit positive two-dimensional example yields distinct limiting slopes at different grid points on arbitrarily fine grids. A single asymptotic rate for the projected game can therefore fail to exist.

## Comparison of the two games

The stage reward at normalized state $`x`$ is $`\log e^*(xAB)`$, where $`e^*`$ is the strictly positive normalizing functional. In the original game the next state is $`xAB/e^*(xAB)`$. Products are taken in chronological order. Their normalized log rewards telescope to the log mass of the product. On the compact section the difference between this sum and the cone escape payoff stays bounded, so division by the horizon gives the same rate.

Restrict the continuous eigenfunction $`v`$ to the grid and call the restriction $`u`$. Its directed Lipschitz bound controls the two errors made by replacing each successor by the nearest grid point. If $`L`$ bounds forward Funk distances and $`U`$ the reverse distances, applying the ordered minimum and maximum gives $`u+\rho-L\le Gu\le u+\rho+U`$. Monotonicity and translation by constants iterate this inequality. Comparing constant terminal payoff zero with the maximum and minimum of $`u`$ accounts for the oscillation term. The same reasoning certifies $`\rho\in[a-U,b+L]`$ from componentwise bounds $`a\le Gw-w\le b`$ on a trial grid vector $`w`$.

## Complexity and scope

With $`N`$ grid points and $`q`$ action pairs, a direct scan performs exactly $`qN^2`$ distance evaluations once and stores $`qN`$ rows of chosen successors and gains. Each backward sweep forms $`qN`$ continuation candidates and takes $`O(qN)`$ table operations.

The Lean project treats the cone eigenfunction, chronological payoff, directional bounds, compact-action approximation and both counterexamples. In one example two absorbing grid points have the exact mean gains $`\log 136`$ and $`\log 129`$ at every positive horizon. [Akian, Gaubert, Marchesini and Morris, §VI](https://arxiv.org/abs/2505.22468v1)

[Guide](GUIDE.pdf) · [Research note](projected-competitive-spectral-radius.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Finite-horizon Hilbert-metric bound for the matrix game](lean/ProjectedShapley/MatrixGame.lean#L139).

The default build target is `ProjectedShapley`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
