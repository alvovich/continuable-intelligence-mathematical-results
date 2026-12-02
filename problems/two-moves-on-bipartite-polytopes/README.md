# Shortest routes of at most two edges on bipartite independent-set polytopes

Cardinal and coauthors ask about the complexity of shortest paths in independent-set polytopes on general bipartite and distance-hereditary graphs. This note decides the threshold of two polytope edges for every bipartite graph. Longer shortest routes and the distance-hereditary class are beyond this result. [Source paper, §6](https://arxiv.org/abs/2604.24132v2)

## Result

For a finite simple bipartite graph $`G=(L\sqcup R,E)`$ and independent sets $`I,J`$, consider the distance along edges of the convex hull of the independent-set indicator vectors. Given adjacency lists and the bipartition, the algorithm returns a shortest route whenever the distance is zero, one or two. Otherwise it reports that the distance exceeds two.

Flipping membership on $`R`$ sends each endpoint to an upper set in a height-two order. For incomparable endpoints, repeated component and closure tests find a common upper neighbor when one exists. Order duality supplies the test for a common lower neighbor. With $`n`$ vertices and $`m`$ edges, the procedure takes $`O(n(n+m))`$ time and $`O(n+m)`$ space. Comparable flipped endpoints take $`O(n+m)`$ time.

## How the algorithm finds an intermediate set

- **Change coordinates.** Orient edges from $`L`$ to $`R`$ and send $`I`$ to $`I\triangle R`$. An independent set becomes a set closed under outgoing edges. The symmetric difference of two endpoints is unchanged. Chvátal's adjacency criterion identifies a polytope edge with a nonempty connected induced difference. Adjacent upper sets must therefore be comparable. Equality and adjacency handle route lengths zero and one.
- **Handle incomparable endpoints.** Put $`P=I\triangle R`$, $`Q=J\triangle R`$, $`H=P\cup Q`$, $`A=Q\setminus P`$ and $`B=P\setminus Q`$. A common upper neighbor must be $`H\cup X`$. Start $`X`$ at all vertices outside $`H`$ and choose anchors in $`A`$ and $`B`$. Retain only vertices connected to the respective anchors in both $`A\cup X`$ and $`B\cup X`$, with all outgoing neighbors still in $`H\cup X`$. Each strict round deletes at least one vertex. Every feasible choice survives every round. At stabilization two final connectivity checks decide feasibility and recover the greatest common upper neighbor. Complementation in the reversed order gives the lower test.
- **Handle comparable endpoints.** If $`P\subsetneq Q`$, a two-edge route through the interval can use an entire component of $`Q\setminus P`$ when the difference has two components. For an intermediate set above both endpoints, a component outside $`Q`$ must touch every component of $`Q\setminus P`$. Labeling components and scanning their incident edges tests this in linear time.

On a star with at least three leaves, all leaves reach the empty set by visiting the singleton center. Excluding that intermediate vertex forces one move per leaf. The algorithm therefore searches outside the interval even when the endpoints are comparable.

## Formal verification

Lean proves Chvátal’s edge criterion for the actual real polytope used here, verifies shortestness when the algorithm returns a route, and certifies the negative answer when it returns none. The measured version bounds both operations and storage in its adjacency-list model.

[Correctness of the returned shortest route](lean/TwoMoveBipartite/RouteCorrectness.lean#L45) · [Certificate for a negative answer](lean/TwoMoveBipartite/RouteCorrectness.lean#L103)

[Guide](GUIDE.pdf) · [Research note](two-moves-on-bipartite-polytopes.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TwoMoveBipartite`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
