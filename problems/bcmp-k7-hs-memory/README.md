# A three-priority game with s+1 states in which Eve needs exactly s+1 memory states

We prove, in a precise form stated by us, that for every $`n\ge2`$ there is a prioritized Borel game on the binary tree with $`n`$ states, three priorities, $`W_1`$ the set of all branches and $`W_2=\emptyset`$, in which the least size of a memory set with which Eve wins is $`n`$; hence every bound $`c(n)`$ on Eve's memory in this class of games satisfies $`c(n)\ge n`$ for every $`n\ge2`$. Bojańczyk, Casares, Manthe and Parys ask in their Conjecture 19 whether one of the players always wins with finite memory, with a bound computable from the numbers of states and priorities, and note in Remark 20 that finite memory for all games would give a uniform bound $`c_{n,k}`$; the theorem is an exact lower bound that any such bound must meet on this class. [Source paper: Conjecture 19, Remark 20 and the game G_s of Proposition 41](https://arxiv.org/abs/2611.10136v1)

## Result

A prioritized game is played on positions $`(w,q)`$ of a node $`w`$ of a tree with finitely many directions and a state $`q`$; every edge moves to a child and carries a priority $`1`$, $`2`$ or $`3`$, and Eve wins a play when its branch lies in $`W_i`$ for the largest priority $`i`$ occurring infinitely often. A strategy with memory $`M`$ updates $`M`$ on every edge of both players and chooses an edge from the memory and the position.

**The game $`H_s`$.** Directions $`c_1,\dots,c_{2s}`$ ordered by index, and $`C_t=\{c_1,\dots,c_{2t}\}`$. States: $`p`$ (Eve) and $`q_1,\dots,q_s`$ (Adam); start $`(\varepsilon,q_s)`$. At every node $`w`$:

- from $`(w,q_i)`$ every edge has priority $`1`$: for every $`d\in C_i`$ a filler to $`(wd,q_i)`$ and, for every $`i'<i`$, a switch to $`(wd,q_{i'})`$; and for every level $`j`$ the request $`r_j(w,i)`$ to $`(wc_{2j-1},p)`$;
- from $`(w,p)`$ with $`w`$ ending in $`c_{2j-1}`$: priority $`2`$ to $`(wc_{2j},q_j)`$, or priority $`3`$ to $`(wc_1,q_j)`$;
- from $`(w,p)`$ otherwise, one edge of priority $`1`$ to $`(wc_1,q_1)`$, only so that every position has an edge; no edge leads to such a position.

$`W_1`$ is all branches, $`W_2=\emptyset`$, and $`W_3`$ is the set of branches whose largest direction occurring infinitely often has an even index. From the game $`G_s`$ of Proposition 41 of the source, $`H_s`$ keeps Eve's edges and the winning sets; Eve's $`s`$ states become one state that reads the level from the last letter of the node, the state $`\hat q`$ is removed, every $`q_i`$ may request every level, and Adam may move down from $`q_i`$ to every $`q_{i'}`$ with $`i'<i`$.

**Theorem.** For every $`s\ge1`$:

1. $`H_s`$ has $`s+1`$ states, and its sets $`W_1,W_2,W_3`$ are Borel;
2. Eve wins $`H_s`$ with memory $`\{0,1,\dots,s\}`$;
3. for every finite set $`M`$ with $`|M|\le s`$, Eve does not win $`H_s`$ with memory $`M`$;
4. there are a finite set $`Q`$ with $`s+1`$ elements and a prioritized Borel game on $`\{0,1\}^*\times Q`$ with three priorities, $`W_1=\{0,1\}^\omega`$ and $`W_2=\emptyset`$, which Eve wins with memory $`\{0,\dots,s\}`$ and with no memory of at most $`s`$ states.

With $`n=s+1`$: for every $`n\ge2`$ the binary game of item 4 has $`n`$ states and least winning memory exactly $`n`$, so every $`c\colon\mathbb N\to\mathbb N`$ such that, for every $`m`$, in every game of the class (binary tree, three priorities, at most $`m`$ states, Borel sets, $`W_1`$ full, $`W_2`$ empty) that Eve wins she wins with at most $`c(m)`$ memory states, satisfies $`c(n)\ge n`$.

## How the proof works

- **The pointer strategy, $`s+1`$ states.** Eve keeps $`\ell\in\{0,\dots,s\}`$, starting at $`0`$. At $`p`$ after a request of level $`j`$ she answers with priority $`3`$ and resets $`\ell:=0`$ if $`\ell\ge j`$, and otherwise answers with priority $`2`$ and sets $`\ell:=j`$. Without priority $`3`$ the pointer only rises, so priority $`2`$ is never the largest recurring one; if priority $`3`$ recurs and the largest recurring direction were odd, $`c_{2J-1}`$, a request of level $`J`$ would be answered with $`c_{2J}`$, so late requests have levels below $`J`$, the state levels stay below $`J`$, and $`c_{2J-1}`$ stops occurring.
- **Reach sets.** Against a strategy $`S`$ of Eve with finite memory $`M`$, $`R_b(c,x)`$ is the set of memory values with which a path from the configuration $`c`$ that uses only $`c_1,\dots,c_b`$ arrives at the position $`x`$. The claim $`L(t)`$: from every reachable configuration at $`q_t`$ some position $`(u,q_i)`$ with $`i\le t`$ has $`|R_{2t}(c,(u,q_i))|\ge t+1`$.
- **Priority-3 node.** If $`S`$ wins, from a reachable configuration at $`q_t`$ Adam reaches a node $`w_1`$ below which, at every node and every $`q_i`$ with $`i\le t`$, some reachable memory value answers the request of level $`t`$ with priority $`3`$; otherwise a loop of priority-$`2`$ answers loses for Eve, since $`W_2=\emptyset`$.
- **Descent inside one game.** Adam's switch from $`q_t`$ to $`q_{t-1}`$ in direction $`c_1`$ brings the level-$`(t-1)`$ claim into play: with the cap $`|R_{2t}|\le t`$, the memory values reachable with the smaller directions are all of them, so a loop of requests of level $`t`$ answered with priority $`3`$ makes $`c_{2t-1}`$ the largest recurring direction, which is odd. So $`L(t)`$ holds, and $`L(s)`$ at the start gives $`|M|\ge s+1`$.
- **The binary tree.** A simulation of finitely branching games on the binary tree that keeps states, priorities and winning memories for both players carries both bounds to a binary game with $`s+1`$ states.

In our reading, the lower bound follows the scheme of the authors' proof of their Lemma 42 for $`G_s`$ (Claims 43 and 44 and the final play), with the level induction inside one game from the companion result on $`G_s`$; the game $`H_s`$ and the proofs for it are ours. For $`s=1`$, at $`q_1`$ every edge has priority $`1`$ and goes to $`q_1`$ in either direction or to $`p`$ in direction $`c_1`$, and $`W_3`$ is the set of branches with $`c_2`$ infinitely often: a two-state game in which Eve needs two memory states.

## Formal verification

Lean proves all four items for every $`s\ge1`$, the bound $`c(n)\ge n`$ for every $`n\ge2`$, and every lemma of both directions, including the loop lemma and the induction $`L(t)`$. The pointer strategy, the loop lemma and the binary simulation come from companion results of this collection, and their Lean modules are copied into the project and proved there. Cited from the source and outside Lean: the wording of Definitions 1 and 18, Conjecture 19, Remark 20, the sentences of its Section 5.3 on finitely branching games and their simulation on the binary tree, Proposition 41 with the definition of $`G_s`$, Lemma 42, Claims 43 and 44, the fragment of $`G_s`$ isomorphic to $`G_{s-1}`$ and the final play of its proof. Our reading of the source, outside Lean: the lower bound follows the scheme of the proof of Lemma 42; the edges of an arena may depend on the node; the class with $`W_1`$ full and $`W_2`$ empty, for Eve, is ours and narrower than the class of Remark 20.

[All four items for every s ≥ 1](lean/BCMPK7/Main.lean#L14 "BCMPK7.main") · [For every n ≥ 2 a binary game with n states and least memory n](lean/BCMPK7/Bound.lean#L27 "BCMPK7.exists_alt_isLeast") · [Every memory bound satisfies c(n) ≥ n](lean/BCMPK7/Bound.lean#L43 "BCMPK7.bound_ge")

[Guide](GUIDE.pdf) · [Research note](bcmp-k7-hs-memory.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK7`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
