# A Hamilton cycle for PSD zero forcing on the gem

Curtis, Flagg and Hogben ask for a graph whose positive semidefinite (PSD) zero forcing sets admit a Hamilton cycle under single-vertex additions and removals. The five-vertex gem supplies a witness.

Label the universal vertex $`0`$ and take $`4,1,2,3`$ as the path through the remaining vertices. A set forces the gem exactly when it contains one of the pairs $`01,02,03,04,14,23`$. These six minimal sets generate 22 forcing sets. The note exhibits a closed tour visiting all 22 once, and the Lean proof checks its support, length and every adjacency. Imposing a size cap of two, three or four destroys Hamiltonicity in this example.

## How to check the witness

For a blue seed $`B`$, a blue vertex may force a white neighbor if that neighbor is its only neighbor in the corresponding connected component of the white induced graph. As more vertices turn blue, each remaining white component can only shrink. Consequently a successful chronology can be replayed from any superset of its starting seed, skipping targets already colored.

For instance, from $`01`$ vertex $`1`$ forces $`2`$ in the white component $`23`$, after which the hub forces $`3`$ and $`4`$ in their singleton components. The note gives chronologies for the other five pairs. A seed avoiding every listed pair is contained in one of $`0`$, $`12`$, $`13`$, $`24`$, $`34`$. These five sets have no initial legal force. Monotonicity then gives both directions of the characterization, including exclusion of every singleton.

There are fifteen successful seeds containing the hub. A successful seed omitting it must contain $`14`$ or $`23`$, contributing four choices for each pair and one common choice. This gives the count $`15+4+4-1=22`$. With digit strings denoting sets, the following cycle gives an independently inspectable certificate.

```text
01 → 013 → 03 → 034 → 04 → 014 → 14 → 134 → 0134 → 01234 → 0124
→ 124 → 1234 → 234 → 23 → 123 → 0123 → 023 → 0234 → 024 → 02 → 012 → 01
```

## Formal scope and size restrictions

At sizes two through five, the numbers of forcing sets are $`6,10,5,1`$. Each move changes the parity of set size, so an imbalance between parity classes excludes Hamiltonicity at each smaller cap. The minimal pairs nevertheless lie in one connected component at cap three. Lean checks these counts, the connectivity claim, and the explicit cycle against mathlib's definition of a Hamiltonian cycle. The construction answers the source's existence question for the full graph of successful sets. [Curtis, Flagg and Hogben, §4.1](https://doi.org/10.1007/s44007-026-00207-y)

[Guide](GUIDE.pdf) · [Research note](psd-tar-hamilton-cycle.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Hamiltonicity of the PSD forcing graph of the gem](lean/PSDTAR.lean#L441).

The default build target is `PSDTAR`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
