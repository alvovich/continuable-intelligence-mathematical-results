# Finitely branching prioritized games on the binary tree with the same states, priorities and memory

We prove, in a precise form stated by us, that every prioritized game on a tree with finitely many directions has a game on the binary tree with the same states and priorities, winning sets pulled back along a continuous decoding of branches, and the same winning memories for both players, and with it Proposition 41 of Bojańczyk, Casares, Manthe and Parys on the binary tree: for every $`s`$ there is a prioritized Borel game on the binary tree with three priorities, $`2s+1`$ states, $`W_1`$ full and $`W_2`$ empty that Eve wins with $`s+1`$ memory states and with no memory of at most $`s`$ states. The authors state without proof that finitely branching games "can be simulated by prioritized Borel games over the binary tree, in a way that adds neither priorities nor states"; we prove it, in this form, for the memory of either player. They state Proposition 41 with their game $`G_s`$ on a tree of branching $`2s`$; their ancillary Lean files transfer the memory bounds to a binary encoding whose number of states grows. [Source paper: Section 5.3 and Proposition 41](https://arxiv.org/abs/2611.10136v1)

## Result

A prioritized game with $`k`$ priorities on a tree with a finite set $`D`$ of directions is played on positions $`(u,q)`$ of a node $`u\in D^*`$ and a state $`q\in Q`$; every edge moves to a child and carries a priority in $`\{1,\dots,k\}`$, and Eve wins a play when its branch lies in $`W_i`$ for the largest priority $`i`$ occurring infinitely often. A strategy with memory $`M`$ updates $`M`$ on every edge of both players and chooses an edge from the memory and the position.

**Theorem (binary simulation).** For every finite set $`D`$, every set $`Q`$, finite or not, every $`k`$ and every prioritized game $`G`$ on $`D^*\times Q`$ with $`k`$ priorities, there are a prioritized game $`G'`$ on $`\{0,1\}^*\times Q`$ with $`k`$ priorities and a continuous map $`\mathrm{dec}\colon\{0,1\}^\omega\to D^\omega`$ such that $`W'_i=\mathrm{dec}^{-1}(W_i)`$ for every $`i`$ and, for both players $`P`$ and every set $`M`$, $`P`$ wins $`G`$ with memory $`M`$ if and only if $`P`$ wins $`G'`$ with memory $`M`$.

**Theorem (Proposition 41 on the binary tree).** For every $`s\in\mathbb N`$ there are a finite set $`Q`$ with $`2s+1`$ elements and a prioritized Borel game on $`\{0,1\}^*\times Q`$ with three priorities, $`W_1=\{0,1\}^\omega`$ and $`W_2=\emptyset`$, which Eve wins with memory $`\{0,\dots,s\}`$ and, for every finite $`M`$ with $`|M|\le s`$, does not win with memory $`M`$.

So the binary game keeps the set of states and the number of priorities, and, because $`\mathrm{dec}`$ is continuous, it keeps Borel sets, the full set and the empty set. As a consequence, every $`c`$ such that, for every $`n`$, in every game of the class (binary tree, three priorities, at most $`n`$ states, Borel sets, $`W_1`$ full, $`W_2`$ empty) that Eve wins she wins with at most $`c(n)`$ memory states, satisfies $`c(2s+1)\ge s+1`$; for $`s=1`$, $`c(3)\ge2`$.

## The construction

- **Block codes.** Fix an injective code $`c\colon D\to\{0,1\}^b`$ with $`b=\max(1,\lceil\log_2|D|\rceil)`$. A node $`u=d_1\cdots d_n`$ becomes the binary word $`c(d_1)\cdots c(d_n)`$; a branch is decoded block by block, an unused block decoding to a fixed direction, so $`\mathrm{dec}`$ is continuous and inverts the encoding.
- **The binary game.** At a binary node made of the code of $`u`$ followed by a partial block $`P`$, the state $`q`$ moves by one bit $`x`$ when $`Px`$ begins the code of a direction $`d`$ available at $`(u,q)`$ in $`G`$. Inside a block the edge has priority $`1`$ and keeps the state; the last bit of the block carries the priority and the target state of the edge of $`G`$. Owners are those of $`(u,q)`$. A block of $`b`$ binary edges has $`b-1`$ intermediate levels, as in the source's sentence.
- **Blocks are edges.** Any $`b`$ consecutive binary edges from the start of a block are the block of exactly one edge of $`G`$, so binary plays are encodings of plays of $`G`$. The branch decodes to the branch of $`G`$, and the largest priority seen infinitely often is the same, since the inserted edges have the least priority $`1`$; so each player wins a play exactly when they win its encoding.
- **Memory both ways.** A strategy of $`G`$ with memory $`M`$ lifts to the binary game by updating only at the last edge of a block and spelling out the chosen direction bit by bit; a binary strategy with memory $`M`$ drops to $`G`$ by composing its updates along a block and following it through the block. Both keep the same $`M`$.
- **Proposition 41.** Applied to the game $`G_s`$ of the source, on the tree of branching $`2s`$ with $`2s+1`$ states, in which Eve needs exactly $`s+1`$ memory states (a companion result of this collection), the simulation gives the binary game; for $`s=0`$ a one-state game does it.

For example, with four directions and the code, chosen here for illustration, $`c_1\mapsto00`$, $`c_2\mapsto01`$, $`c_3\mapsto10`$, $`c_4\mapsto11`$, Adam's request of level $`2`$ in $`G_2`$, priority $`1`$ and direction $`c_3`$ into $`p_2`$, becomes the bit $`1`$ with priority $`1`$ in state $`\hat q`$ and then the bit $`0`$ with priority $`1`$ into $`p_2`$.

## Formal verification

Lean proves both theorems as stated, for every finite $`D`$, every type of states and every $`k`$, together with every lemma of the construction: the code and the continuity of the decoding, the block lemma, the correspondence of plays, branches and winners, the transfer of strategies with memory in both directions, the preservation of Borel sets, the bound $`c(2s+1)\ge s+1`$ and its case $`c(3)\ge2`$. The theorem on $`G_s`$ is the main theorem of a companion result whose Lean modules are copied into the project and proved there. Cited from the source and outside Lean: the wording of Definition 18, Conjecture 19, the sentence of its Section 5.3 on the simulation, Proposition 41 with the game $`G_s`$ and Lemma 42, and two sentences of its ancillary comparison of paper and formalization. Read from the source: "simulated" by its use, the transfer of memory bounds, and "adds neither priorities nor states" as the same set of states and the same number of priorities.

[Binary simulation and Proposition 41 on the binary tree](lean/BCMPK5/Main.lean#L46 "BCMPK5.main") · [The binary simulation](lean/BCMPK5/Main.lean#L25 "BCMPK5.binarySimulation") · [Same winning memories in G and its binary game](lean/BCMPK5/Memory.lean#L378 "BCMPK5.winsWithMemory_bin_iff") · [Proposition 41 on the binary tree](lean/BCMPK5/Main.lean#L34 "BCMPK5.prop41Binary")

[Guide](GUIDE.pdf) · [Research note](bcmp-k5-binary-simulation.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK5`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
