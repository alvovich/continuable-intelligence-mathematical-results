# Counting maximal vicinal prefixes for token jumping

Ismaili Alaoui asks whether token jumping and token sliding are fixed-parameter tractable in the Dilworth number. This note measures the size of one representation for token jumping and gives matching exponents for even widths. A lower bound on the representation size leaves room for algorithms that avoid enumerating it. [Source paper, §5](https://arxiv.org/abs/2607.10629v2)

## Result

Partition the vertices of an $`n`$-vertex graph into $`d`$ vicinal chains, ordered so that $`u`$ preceding $`v`$ implies $`N(u)\subseteq N[v]`$. A prefix vector records how many initial vertices to take from each chain. Among vectors whose union is independent, the number maximal in coordinatewise order is at most

```math
d^d(n+1)^{\lfloor d/2\rfloor}.
```

For $`r\ge1`$ and $`L\ge2`$, a graph of Dilworth number $`d=2r`$ on $`n=2rL`$ vertices has exactly $`(L+1)^r`$ maximal vectors. Each selects $`k=rL`$ vertices, and all belong to one token-jumping component. Thus the exponent of $`n`$ is attained for even $`d`$, even within a single reachable component.

## Why the exponent is half the number of chains

- **Encode a maximal vector by tight inequalities.** For chain $`i`$, let $`u_i`$ be its longest independent prefix. For $`i\ne j`$, let $`f_{ij}(t)`$ be the longest independent prefix in chain $`i`$ compatible with the first $`t`$ vertices of chain $`j`$. A feasible vector satisfies $`a_i\le u_i`$ and $`a_i\le f_{ij}(a_j)`$. At maximality every coordinate has at least one tight bound, since otherwise that coordinate could be increased by one.
- **Count the free coordinates.** Choose one tight witness for each index $`i`$ and record an arrow to its witness chain, using a loop for $`a_i=u_i`$. A loop fixes its coordinate. On every longer directed cycle, one seed coordinate determines the remaining coordinates by evaluating the equations against the arrows. The attached trees are determined the same way. There are at most $`\lfloor d/2\rfloor`$ disjoint nontrivial cycles, at most $`d^d`$ arrow maps, and at most $`n+1`$ choices per seed.
- **Realize the exponent in a single component.** Take $`r`$ disjoint half-graphs with $`L`$ vertices on each side. Each maximal pair of prefixes has lengths $`(s_i,L-s_i)`$ for an independently chosen $`0\le s_i\le L`$. The eligible vector graph is the Cartesian product of $`r`$ paths, since neighboring vectors transfer one terminal vertex in one component. The first vertices of the $`2r`$ sides are pairwise incomparable, giving the claimed Dilworth number.

The reachability reduction first moves tokens toward the start of their own chains. Inside a fixed maximal prefix the independent $`k`$-subsets are connected by exchanges. Two such families touch by an exchange when their maximal prefixes share $`k-1`$ vertices, and overlap when they share at least $`k`$. These facts explain both the component criterion and its restriction to token jumping. On an edgeless two-vertex chain the two singleton states have identical occupancy and cannot be joined by a slide.

## Formal verification

Lean verifies the tight-witness encoding, the upper bound, and the exact width, count and connectivity of the extremal family. It also verifies normalization to prefixes and the independent-box crossing criterion. The written proof of Proposition 1 composes those ingredients to characterize endpoint reachability.

[Upper bound on maximal prefix vectors](lean/VicinalCapacity/Model.lean#L179) · [Attainment at even width](lean/VicinalCapacity/Exponent.lean#L31)

[Guide](GUIDE.pdf) · [Research note](vicinal-prefix-counting.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `VicinalCapacity`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
