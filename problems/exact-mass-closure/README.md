# Closure of exact atomic masses

Which matrices can occur as the atom at zero of a positive $`2\times2`$ matrix measure on $`[0,1]`$? Prescribe trace-pairing moments $`1,0,0`$ for the tests $`I_2`$, $`\mathop{\mathrm{diag}}\nolimits(-x,1)`$ and $`\mathop{\mathrm{diag}}\nolimits(0,x)`$, respectively. Let $`P_1=\mathop{\mathrm{diag}}\nolimits(1,0)`$. A Hermitian matrix $`A`$ with diagonal $`(a,d)`$ occurs exactly when

```math
A\succeq0\quad\text{and}\quad\bigl(A=P_1\ \text{or}\ (d\gt 0\ \text{and}\ a+2d\le1)\bigr).
```

Every such mass is attained by a measure with at most two atoms. The closure is the entire slice $`A\succeq0`$, $`a+2d\le1`$, and the missing points are precisely $`aP_1`$ for $`0\le a\lt 1`$.

This explicit nonclosed mass set addresses a case of Mädler and Schmüdgen’s question on closedness of exact masses (*Linear Algebra and its Applications* 702, 2024, Question 6.14). The note also describes exact masses and their closure as fibers of convex sets for continuous matrix tests on a compact Hausdorff space with a uniformly positive test.

## Where closedness fails

1. The moment against $`\mathop{\mathrm{diag}}\nolimits(0,x)`$ forces the lower-right scalar measure to vanish on $`(0,1]`$. Positivity of every matrix assigned to a Borel set then forces its off-diagonal entries there to vanish. The whole off-zero measure has the form $`P_1\nu`$ with $`\nu`$ a positive scalar measure.
2. The identity test fixes its total mass at $`\ell=1-a-d`$. The remaining test gives $`d=\int_{(0,1]}x\,d\nu`$. If $`\ell=0`$, positivity forces $`A=P_1`$. If $`\ell\gt 0`$, the strictly positive coordinate on $`(0,1]`$ gives $`0\lt d\le\ell`$. Conversely, the measure $`A\delta_0+\ell P_1\delta_{d/\ell}`$ realizes every such pair of parameters.
3. Put $`P_2=\mathop{\mathrm{diag}}\nolimits(0,1)`$. For any matrix in the closed slice, $`(1-t)A+(t/4)P_2`$ is attainable for $`0\lt t\le1`$ and tends to $`A`$ as $`t`$ decreases to zero. This proves the full closure formula, including zero among the missing exact masses.

## Formal scope

Lean verifies the interval calculation for positive Borel matrix measures, its two-atom witnesses and the missing boundary. The general compact result uses a finite-dimensional space of continuous matrix tests containing a uniformly positive test and a moment functional represented by a positive matrix measure. With positive moment on the normalizing test, the note marks atoms at the chosen site and records their matrix weights alongside normalized moments. On the minimal face carrying the prescribed normalized moment, the fiber of their convex hull gives all attainable masses. Taking the closure of the off-site atoms before forming the fiber gives the closure of the mass set. Lean proves both formulas and the marked cubature step. With scalar continuous tests and a uniformly positive test on a compact space, the exact mass set is closed. The note also gives a measurable scalar example with a missing endpoint.

[Source question](https://arxiv.org/abs/2311.10179) · [Exact-mass cubature](https://arxiv.org/abs/2310.00957)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](exact-mass-closure.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Characterization of the attainable masses in Lean](lean/ExactAtomicMasses/IntervalMeasured.lean#L133)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
