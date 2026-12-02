# A linear vertex kernel preserving vertex-cover reconfiguration distance

Bousquet and Cranston identify the existence of a linear vertex kernel for token-jumping vertex cover reconfiguration on arbitrary graphs as open, following a quadratic bound of Mouawad and coauthors. Here a kernel is a polynomial-time reduction to an equivalent instance with a bounded number of vertices. [Source paper, §1](https://doi.org/10.4230/LIPIcs.STACS.2026.19)

## Result

Let $`S,T`$ be vertex covers of size $`k`$ in a finite simple graph $`G`$. A polynomial-time matching construction selects an induced subgraph $`G[R]`$ such that $`S\cap R,T\cap R`$ have equal size $`k'\le k`$, and $`|R|\le 2k'`$. Their minimum number of token jumps in $`G[R]`$ equals that of $`S,T`$ in $`G`$, including infinite distance. A token jump exchanges one occupied vertex for another while preserving a cover.

The same subgraph works for token addition and removal, even when the endpoint covers have different sizes. If $`h`$ tokens are removed from each endpoint, then for every original capacity $`K\ge\max(|S|,|T|)`$ the reduced capacity is $`K-h`$. The construction is independent of the capacity and of the requested path-length bound.

## Extracting the kernel from the two covers

- **Locate the removable vertices.** Write $`D=S\cap T`$ and $`U=V\setminus(S\cup T)`$. Every neighbor of a vertex in $`U`$ lies in $`D`$. Compute a maximum matching between $`U`$ and $`D`$, then follow alternating paths from unmatched vertices in $`U`$. Let $`W`$ and $`H`$ be the reached vertices on the two sides. The absence of an augmenting path gives $`H=N(W)`$ with $`H`$ matched into $`W`$. The unreached outside vertices $`U\setminus W`$ are matched into $`D\setminus H`$.
- **Bound the remainder.** Remove $`W\cup H`$ and put $`h=|H|`$. The second matching bounds the number of surviving outside vertices by $`|D|-h`$. Counting the surviving vertices of $`S\cup T`$ gives $`|R|\le |S|+|T|-2h`$, including when the original endpoints have different sizes.
- **Project and lift paths.** Every cover contains at least $`h`$ vertices of the deleted part because the first matching has $`h`$ disjoint edges there. Projection to $`R`$ thus lowers the capacity by at least $`h`$. A reduced cover lifts by adjoining $`H`$, which covers every edge lost in the reduction. For addition and removal, deleting repeated states yields both path inequalities. For a jump path, projected states may have fewer than $`k'`$ tokens. Pad the current state to size $`k'`$ and exchange a redundant vertex whenever the next projection introduces a new vertex. Each original jump costs at most one reduced jump. The endpoint already has size $`k'`$, and the lift preserves each jump.

Classical crown reductions for vertex cover supply the matching construction. The projection and fixed-size padding arguments explain why this particular crown preserves distances between the supplied endpoints. The kernel bound counts vertices. The reduction itself does not compute a shortest reconfiguration route.

## Formal verification

Lean verifies the output graph of a residual-augmentation matching implementation, a polynomial operation bound, and both path equivalences for every length budget. The written direct proof of token-jumping preservation has its own formal counterpart, so it does not require the cited conversion from addition–removal distance.

[Joint kernel for both reconfiguration rules](lean/VertexCoverKernel/Kernel.lean#L255) · [Correctness of the computed kernel](lean/VertexCoverKernel/ConstructKernel.lean#L24)

[Guide](GUIDE.pdf) · [Research note](vertex-cover-reconfiguration-kernel.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `VertexCoverKernel`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
