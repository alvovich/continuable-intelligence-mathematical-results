# Positive reachable reduction for continuous-time Metzler systems

Cortese, Grigoletto, Ticozzi and Ferrante asked how to extend their reachable-space reduction to continuous-time systems with a general Metzler generator (arXiv:2406.11696v4, §V). Let $`A`$ have nonnegative off-diagonal entries, let $`B,C`$ be entrywise nonnegative, and let the columns of $`V`$ form a basis of the reachable space of $`(A,B)`$, of dimension $`q\gt 0`$. [Source paper](https://arxiv.org/abs/2406.11696v4)

A nonnegative reachable retraction exists exactly when a selector $`S`$ of $`q`$ rows makes $`SV`$ invertible and $`V(SV)^{-1}`$ entrywise nonnegative. In that case $`J=V(SV)^{-1}`$ and $`E=S`$ give $`EJ=I_q`$. The reduced generator $`D=EAJ`$ is Metzler and the reduction preserves the impulse response exactly,

```math
Ce^{tA}B=(CJ)e^{tD}(EB).
```

Using the same $`E,J`$ with any other Metzler generator and nonnegative input and output matrices still preserves the signs required for a positive system. The guide explains the additional invariance conditions under which the perturbed response is also exact.

## Why the row test is necessary

The reachable space $`R`$ is the smallest $`A`$-invariant subspace containing the columns of $`B`$. Adding $`cI`$ with $`c`$ large enough makes the generator entrywise nonnegative and leaves $`R`$ unchanged. A nonnegative reachable retraction consists of nonnegative matrices $`J,E`$ such that $`EJ=I_q`$ and $`\mathop{\mathrm{im}}\nolimits J=R`$.

For each index $`i`$, the positive diagonal entry $`(EJ)_{ii}`$ supplies an index $`s_i`$ with $`E_{i s_i}J_{s_i i}\gt 0`$. Every off-diagonal entry $`(EJ)_{ij}`$ vanishes. Since all summands are nonnegative, $`J_{s_i j}=0`$ for $`j\ne i`$. The selected rows of $`J`$ therefore form a positive diagonal matrix. Changing from this basis to $`V`$ gives exactly the row test in the statement. In the reverse direction the explicit $`E,J`$ obtained from a successful test already satisfy the retraction identities.

The projection $`JE`$ fixes $`R`$. Hence $`AJ=J(EAJ)`$ and $`B=J(EB)`$. Taking powers and summing the exponential series proves the impulse-response identity for every real $`t`$. Compressing $`A+cI`$ gives $`EAJ+cI_q\ge0`$, which proves the required off-diagonal signs for the generator.

## Formal scope and perturbations

The code proves the equivalence for a nonzero reachable space, including the full-dimensional case. It checks the forced and initial-state responses, reduced reachability, and inheritance of Hurwitz stability under exact restriction. For a perturbed system the same maps give an exact restriction whenever the new generator preserves $`R`$ and the new input range lies in $`R`$. The note exhibits arbitrarily small admissible perturbations for which the transfer function acquires a double pole. A one-state model cannot realize it, even after refitting its coefficients. Both the resolvent computation and the one-state obstruction appear in the Lean project.

[Reachable-space retraction criterion in Lean](lean/MetzlerReachableReduction/ExactCriterion.lean#L116)

[Guide](GUIDE.pdf) · [Research note](metzler-reachable-reduction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
