# Shortest exchanges between unions of arborescences

Kobayashi, Mahara and Schwarcz ask whether a shortest sequence of single-arc exchanges between unions of $`k`$ arc-disjoint spanning out-arborescences can be found in polynomial time (*Reconfiguration of the union of arborescences*, Algorithmica, 2025, §9). This result treats the case of bounded strongly connected component size. [Source paper](https://doi.org/10.1007/s00453-025-01310-2).

Let $`D=(V,A)`$ be a finite nonempty digraph whose strongly connected components have at most $`s`$ vertices. For $`k\ge 1`$ and two feasible arc sets, the search returns a shortest feasible exchange sequence or establishes that the sets are disconnected. It handles both a prescribed common root and unrestricted roots. The exchange graph splits as a Cartesian product over components, so the global distance is the sum of local distances. Compressing parallel arcs while retaining their membership in both endpoints yields a bound of $`8(k+1)^{40s^2}(|V|+|A|+1)^4`$ probes in the search’s counting model.

## Proof outline

1. Group arcs by the strongly connected component of their heads. A feasible packing has all roots in the unique source component. In every other component, replace the tails of incoming arcs from outside by a dummy root, keeping each arc identifier. A packing restricts to local packings. Conversely, restoring the original tails and gluing in topological order reconstructs a global packing.
2. Each component contributes a fixed number of selected arcs. A single exchange therefore changes just one component. To search a component, group parallel arcs by their local endpoints and by two bits recording membership in the specified initial and final sets. A state becomes a vector of counts. Permutations within classes preserve feasibility and lift adjacent count vectors to actual exchanges. Each endpoint vector has a unique representative, so compression preserves the distance between those endpoints.
3. Breadth-first search on the count vectors uses minimum-cut tests for packing feasibility. Fixed roots give the rooted cut inequalities. For unrestricted roots, an auxiliary source accounts for the missing indegrees. The lifted local paths concatenate to a shortest path on the original arc identifiers. The bound counts charged probes, including the feasibility search.

## Formal scope

The Lean development constructs the components, implements the quotient search, verifies shortest-path reconstruction and bounds charged probes. Edmonds’s rooted packing criterion and the super-root construction are identified with the source paper in the note. The result gives polynomial time for each fixed component-size bound. The general problem with unbounded component size and $`k\gt 1`$ remains outside this theorem.

[Probe bound for the search on an input digraph in Lean](lean/ArborescenceDistances/Timing.lean#L97) · [Additivity of factor distances](lean/ArborescenceDistances/Distance.lean#L160)

[Guide](GUIDE.pdf) · [Research note](arborescence-exchange-distances.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
