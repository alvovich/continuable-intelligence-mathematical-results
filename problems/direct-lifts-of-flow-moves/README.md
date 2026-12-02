# Direct lifts of nowhere-zero flow moves

Consider a cycle move between nowhere-zero flows modulo $`k`$ on a finite loopless oriented graph that may have parallel edges, with $`k\ge 2`$. Orient the cycle along its traversal, let $`r`$ be the vector of canonical residues, and let $`c\in\{1,\ldots,k-1\}`$ be the increment. Write $`B`$ for the incidence matrix. The move lifts to **one** integer cycle move exactly when a binary selector $`y`$ with $`By=Br/k`$ satisfies at least one condition below.

- $`y_e=1`$ at every cycle edge with $`r_e+c\gt k`$. The lifted increment is $`c`$.
- $`y_e=0`$ at every cycle edge with $`r_e+c\lt k`$. The lifted increment is $`c-k`$.

For each $`k\ge 6`$, a loopless graph on $`4k+3`$ vertices has adjacent modular flows whose integer lifts have minimum distance two. In the connectivity problem of Esperet, Hendrey, Lagoutte, Marseloo, Norin and Steiner, this identifies a family of modular edges that require a detour and gives a shortest integer route for each witness.

## Why there are two tests

1. For a finite loopless graph, possibly with parallel edges, an integer lift has the unique expression $`F=r-ky`$. The allowed nonzero values of magnitude at most $`k-1`$ force each $`y_e`$ to be zero or one. Conservation gives the common equation for its incidence vector.
2. Around an oriented cycle, conservation makes the change between adjacent lifts a single integer $`t`$. Its residue is $`c`$ and its absolute value is at most $`2(k-1)`$. In all cases with $`t\ge c`$, the upper bound on edge values forces the first selector condition. In the remaining cases $`t\le c-k`$ and the lower bound forces the second. Conversely, a selector satisfying either system gives the corresponding admissible move.
3. The obstruction uses a cycle of length $`4k`$ and three hubs attached by spokes. Adding three along the outer cycle gives a modular move. Two cut balances rule out the two selector systems separately. Explicit integer flows nevertheless traverse two shorter cycles using increments $`3-k`$ and $`3`$. All edge values stay in range, including at $`k=6`$.

## Formal scope

Lean verifies the binary criterion, the cut obstructions, the simple cycle traversals, and the two-step bypass at every $`k\ge6`$. To relate the calculation to global connectivity, the note uses Tutte's existence of lifts and the published connected-fiber lemma. These allow consecutive lifted moves to be joined inside a common fiber. The example removes one direct edge while retaining a path between its endpoints.

[Source question](https://arxiv.org/abs/2512.17342v4) · [Goel’s rounding and small-modulus results](https://arxiv.org/abs/2610.40863v2)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](direct-lifts-of-flow-moves.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Two-move bypass and direct-lift obstruction in Lean](lean/ModularFlowLifting/Cycles.lean#L332)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
