# Reconstruction from the power-domination TAR graph

Which complete bipartite graphs are determined by the graph of their power-dominating sets, with two sets adjacent when one vertex is added or removed? For positive integers $`s,t`$, the TAR graph determines $`K_{s,t}`$ among graphs without isolated vertices exactly when $`s\ne 2`$ and $`t\ne 2`$. This settles the reconstruction conjecture of Bjorkman, Bozeman, Ferrero, Flagg, Grood, Hogben, Jacob and Reinhart in *Power Domination Reconfiguration*.

The formal rigidity theorem fixes a labeled bipartition $`A\sqcup B`$ with both sides of size at least three. If an isolate-free graph has the same power-dominating sets as the complete bipartite graph on these parts, it is that graph up to isomorphism. Its bipartition either agrees with the given one or exchanges one vertex across the two sides. An exchange requires $`|A|=|B|=3`$. The note combines this theorem with the published TAR relabeling theorem and small cases to obtain the full classification.

## From failed seeds to the bipartition

Power domination starts by observing the closed neighborhood of a seed. Each later move allows an observed vertex with exactly one unobserved neighbor to observe that neighbor. In the complete bipartite graph every seed meeting both parts succeeds immediately. A nonempty seed contained in a single part fails precisely when it omits two or more vertices of that part.

A **fort** is a nonempty vertex set such that each outside vertex has zero or at least two neighbors inside. The complements of the maximal failed seeds are exactly the minimal closed neighborhoods of forts. Reading them from the seed family shows that every failed seed in a competing graph stops at its initial closed neighborhood. In particular, each observed vertex outside the seed then has at least two unobserved neighbors.

Apply that observation to seeds obtained by deleting a pair from one part. When all cross degrees are at least two, failure to recover all cross edges would require witnesses in the other part for every omitted pair, in both directions. The resulting binomial bounds force two parts of size three, where degree parity excludes this case. A vertex of cross degree at most one instead forces a star within each part. Exchanging their centers yields a complete bipartition, and the mixed two-vertex seeds force both parts to have size three.

## Formal scope and literature

The formal development also handles the two-vertex case and the indistinguishable seed families of the path and triangle on three vertices. The passage from an isomorphism of full TAR graphs to equality of labeled seed families uses the published relabeling theorem, and the note uses the published star and size-two-part cases. The conjecture is numbered 3.25 in the journal and 3.24 in the first preprint. [Published conjecture](https://doi.org/10.1007/s44007-025-00187-5) · [First preprint](https://arxiv.org/abs/2201.01798v1) · [TAR relabeling theorem](https://doi.org/10.1007/s44007-026-00207-y)

[Guide](GUIDE.pdf) · [Research note](power-domination-reconstruction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Rigidity from equality of power-dominating families](lean/PowerDominationRigidity/Bipartite.lean#L212).

The default build target is `PowerDominationRigidity`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
