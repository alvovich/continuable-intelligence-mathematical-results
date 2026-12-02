# Positive reduction with a prescribed unobservable kernel

Cortese, Grigoletto, Ticozzi and Ferrante characterize output-side reductions of positive linear systems and ask how to test for suitable nonnegative factors. This note gives a linear feasibility test for reductions whose kernel is the entire unobservable space.

Let $`O`$ be a nonnegative matrix of rank $`r`$ with $`n`$ columns, and let the columns of $`U`$ span $`\ker O`$. There exist nonnegative matrices $`E,J`$ with $`EJ=I_r`$ and $`\ker E=\ker O`$ exactly when the column cone of $`O`$ is simplicial. This is also equivalent to feasibility of the following system in the entries of an $`n\times n`$ matrix $`P`$.

```math
P\ge 0,\qquad OP=O,\qquad PU=0.
```

For the observability matrix of a positive system $`(A,B,C)`$, the factors give a reduced system $`(EAJ,EB,CJ)`$ that preserves every output and every Markov parameter. The guide relates the prescribed-kernel criterion to the broader positive-realization problem through a five-state example.

## Why linear feasibility suffices

Write $`N=\ker O`$. A splitting gives $`O=(OJ)E`$, so the columns of $`OJ`$ generate the column cone of $`O`$. If $`OJz=0`$, then $`Jz\in N`$ and $`z=EJz=0`$. These generators are linearly independent. Conversely, take independent cone generators as the columns of $`V`$. Equality of cones gives nonnegative matrices with $`O=VE`$ and $`V=OJ`$. Injectivity of $`V`$ in $`V=VEJ`$ gives the required identity.

The projector associated with the splitting is $`JE`$. In the linear system, $`OP=O`$ gives $`\mathop{\mathrm{im}}\nolimits(I-P)\subseteq N`$, and $`PU=0`$ gives $`N\subseteq\ker P`$. Hence $`P(I-P)=0`$ and $`P`$ is already idempotent. Conversely a nonnegative idempotent can be factored by choosing a minimal set of generating columns. Each retained column has a unique representation of itself by those generators, which yields a left inverse. The test consequently needs no quadratic idempotence constraint.

## Dynamical scope and computation

For the stacked observability matrix with blocks $`CA^k`$, $`0\le k\lt n`$, Cayley–Hamilton identifies $`N`$ with the common kernel at every future time. This makes $`N`$ transition-invariant, so $`A_rE=EA`$ and $`C_rE=C`$ imply the output identities by iteration. In the five-state example the reachable subsystem has dimension four and the transfer function has a three-state positive realization. Matching even the zeroth Markov parameter by nonnegative reduction factors of inner dimension three is impossible there.

Lean checks these identities, the example and the algebraic test. For rational data the note uses rational elimination and polynomial-time linear feasibility to deduce the bit-complexity bound. The rational-to-real feasibility argument and the minimal-realization argument for reachable systems are given in the note. [Cortese et al., Proposition 3](https://arxiv.org/abs/2406.11696v4)

[Guide](GUIDE.pdf) · [Research note](prescribed-unobservable-kernel.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Linear feasibility criterion for a prescribed kernel](lean/PositiveObservableReduction/Generators.lean#L248).

The default build target is `PositiveObservableReduction`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
