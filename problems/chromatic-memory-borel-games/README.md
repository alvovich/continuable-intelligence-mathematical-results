# Chromatic memory bounds for restricted-observation tree games

How many memory states suffice to reproduce a hidden symbol on an infinite binary tree? We adapt the two-priority copying game in Bojańczyk, Casares, Manthe and Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*. We encode the input symbol in the address and mask it from Eve’s decision at the copying step. Her memory receives the symbol once per round. [Source paper, Example 22](https://arxiv.org/html/2611.10136v1)

Let $`R`$ be a compatibility relation between a finite nonempty symbol alphabet and a finite observation alphabet, with at least one compatible observation for every symbol. Its confusion graph $`G_R`$ joins two distinct symbols whenever they share a compatible observation. A deterministic controller with $`k`$ states, required to move legally on its own plays, wins exactly when $`k\ge\chi(G_R)`$. A proper coloring supplies the memory encoding and separates every pair the observation could confuse.

Every finite nonempty graph occurs as $`G_R`$ with at most two compatible symbols per observation. With the full address visible, a positional strategy wins.

## Proof outline

1. In one round Adam chooses a symbol $`a`$ and a compatible observation $`o`$. Eve stores a memory state on receipt of $`a`$, then chooses an echo after seeing $`o`$. With a proper coloring, storing the color of $`a`$ lets Eve recover it uniquely among the symbols compatible with $`o`$. This is the one-shot zero-error side-information coding criterion.
2. Fix any public history and current memory. If the controller has too few states, its update on symbols identifies two adjacent vertices of $`G_R`$. Choose a common observation. Both symbols then induce the same echo. Adam can choose the symbol producing an incorrect echo and choose that symbol as his challenge. The construction applies anew after each public history, so he can repeat it indefinitely.
3. Encode each symbol, observation, echo and challenge into a block of the binary-tree address. A fixed marker passes the symbol to the memory update. The ordinary report exposes the bit position and the permitted public history. The reduction from legal bitwise controllers to round controllers retains intermediate memory updates. In the other direction, the coloring controller can complete its bit choices legally on all its own plays. With the whole address visible, the correct echo bits are already in the current vertex label.

## Formal scope

Lean checks the coding threshold, the all-history counterstrategy, the bitwise equivalence, measurability of the specified reports, and the positional strategy for our arena with the full address visible. The one-round coding criterion is classical and the note identifies it with Witsenhausen’s characteristic graph. Realizing a graph takes one two-symbol observation per edge, with singleton observations available for isolated symbols. The chromatic number measures the exact memory cost of the specified masking rule.

[Exact chromatic threshold for legal bitwise controllers in Lean](lean/BorelVisibility/Bitwise.lean#L873) · [Full-address positional strategy](lean/BorelVisibility.lean#L650)

[Guide](GUIDE.pdf) · [Research note](chromatic-memory-borel-games.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
