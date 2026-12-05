# A three-priority game with s+2 states in which Eve needs exactly s+1 memory states

We prove, in a precise form stated by us, that for every $`n\ge3`$ there is a prioritized Borel game on the binary tree with $`n`$ states, three priorities, $`W_1`$ the set of all branches and $`W_2=\emptyset`$, in which the least size of a memory set with which Eve wins is $`n-1`$. The statement concerns how the memory bound of Bojańczyk, Casares, Manthe and Parys depends on the number of states: their Remark 20 says that if every prioritized Borel game can be won with finite memory, then for fixed numbers of states and priorities there is a uniform bound $`c_{n,k}`$, and their Conjecture 19 asks that the bound be computable. The theorem shows that any such bound on these games satisfies $`c(n)\ge n-1`$. [Source paper: Remark 20, Conjecture 19 and the game G_s of Proposition 41](https://arxiv.org/abs/2611.10136v1)

## Result

The game $`G_s`$ of Proposition 41 of the source has directions $`c_1,\dots,c_{2s}`$, Adam's states $`\hat q,q_1,\dots,q_s`$ and Eve's states $`p_1,\dots,p_s`$: from $`\hat q`$ Adam requests a level $`i`$ by priority $`1`$ and direction $`c_{2i-1}`$ into $`p_i`$; from $`p_i`$ Eve answers with priority $`2`$ and direction $`c_{2i}`$, or priority $`3`$ and direction $`c_1`$, into $`q_i`$; from $`q_i`$ Adam moves by priority $`1`$ in any direction $`c_1,\dots,c_{2i}`$ and stays in $`q_i`$ or returns to $`\hat q`$. $`W_1`$ is all branches, $`W_2=\emptyset`$, and $`W_3`$ holds when the largest direction occurring infinitely often has an even index.

**The game $`G^\flat_s`$.** Merge Eve's states $`p_1,\dots,p_s`$ into one state $`p`$ that reads the level from the last letter of the node: from $`(w,p)`$ with $`w`$ ending in $`c_{2i-1}`$, Eve has exactly the two edges of $`p_i`$ in $`G_s`$, into $`q_i`$; from $`(w,p)`$ with $`w`$ empty or ending in an even direction there is one edge, of priority $`1`$, to $`(wc_1,\hat q)`$, which makes every position have an outgoing edge and lies only at positions that are never reached. The other clauses and the sets $`W_i`$ are those of $`G_s`$. Definition 1 of the source allows this: "Not all edges that move to children need to be available".

**Theorem.** For every $`s\ge1`$:

1. $`G^\flat_s`$ has $`s+2`$ states, its sets are Borel, Eve wins it with memory $`\{0,\dots,s\}`$, and for every finite $`M`$ with $`|M|\le s`$ she does not win it with memory $`M`$;
2. there are a finite set $`Q`$ with $`s+2`$ elements and a prioritized Borel game on $`\{0,1\}^*\times Q`$ with three priorities, $`W_1=\{0,1\}^\omega`$ and $`W_2=\emptyset`$, which Eve wins with memory $`\{0,\dots,s\}`$ and with no memory of at most $`s`$ states.

With $`n=s+2`$: for every $`n\ge3`$ the binary game of item 2 has $`n`$ states and least winning memory $`n-1`$. Hence every $`c\colon\mathbb N\to\mathbb N`$ such that, for every $`m`$, in every game of the class (binary tree, three priorities, at most $`m`$ states, Borel sets, $`W_1`$ full, $`W_2`$ empty) that Eve wins she wins with at most $`c(m)`$ memory states, satisfies $`c(n)\ge n-1`$ for every $`n\ge3`$; for $`n=2s+1`$ this is $`c(2s+1)\ge 2s`$.

## How the proof works

- **Only one level is reachable at each Eve position.** In $`G_s`$ every reachable position with state $`p_i`$ sits at a node ending with $`c_{2i-1}`$, because the only edges into $`p_i`$ come from $`\hat q`$ with direction $`c_{2i-1}`$. So in $`G^\flat_s`$ the level can be read from the last letter.
- **Transfer of memory through reachable parts.** For two prioritized games on the same tree with the same sets $`W_i`$, maps of states $`\varphi`$ and $`\psi`$ that preserve owners and match the edges at every reachable position, label for label and direction for direction, give the same winning memories for both players: a winning strategy with memory $`M`$ on one side is pulled back along the matched edges, keeps its memory, and its plays have images with the same labels and the same branch.
- **$`G_s`$ and $`G^\flat_s`$.** With $`\varphi(p_i)=p`$ and $`\psi(w,p)=p_{\lambda(w)}`$, where $`\lambda(w)`$ is the level of the last letter of $`w`$, the hypotheses hold, so Eve's memory in $`G^\flat_s`$ is that of $`G_s`$: exactly $`s+1`$, by the theorem on $`G_s`$.
- **The binary tree.** A simulation of finitely branching games on the binary tree with the same states, the same priorities, winning sets pulled back along a continuous decoding of branches, and the same winning memories for both players carries both memory bounds to a binary game with $`s+2`$ states; continuous preimages of Borel sets are Borel.

For $`s=2`$, $`G^\flat_2`$ has the four states $`\hat q,p,q_1,q_2`$, and Eve needs exactly three memory states in it and in its binary simulation; the source's game $`G_2`$ has five states and needs the same three.

## Formal verification

Lean proves both items of the theorem for every $`s\ge1`$, the bound $`c(n)\ge n-1`$ for every $`n\ge3`$ and its case $`n=2s+1`$, the transfer theorem and every lemma about $`G^\flat_s`$. The theorem on $`G_s`$ (exact memory $`s+1`$) and the binary simulation are main theorems of two companion results of this collection, and their Lean modules are copied into this project and proved there. Cited from the source and outside Lean: the wording of Definitions 1 and 18, Conjecture 19, Remark 20, the sentences of its Section 5.3 on finitely branching games and their simulation on the binary tree, Proposition 41 with the definition of $`G_s`$, and Lemma 42; the game $`G_s`$ is theirs. Read from the source: the edge relation of an arena may depend on the node. The class of games with $`W_1`$ full and $`W_2`$ empty, for Eve, is ours and narrower than the class of Remark 20.

[Item 1 and item 2 for every s ≥ 1](lean/BCMPK4/Main.lean#L16 "BCMPK4.main") · [For every n ≥ 3 a binary game with n states and least memory n − 1](lean/BCMPK4/Bound.lean#L60 "BCMPK4.exists_alt_isLeast") · [Transfer of winning memories through reachable positions](lean/BCMPK4/Transfer.lean#L377 "BCMPK4.winsWithMemory_transfer") · [Every memory bound satisfies c(n) ≥ n − 1](lean/BCMPK4/Bound.lean#L75 "BCMPK4.bound_ge")

[Guide](GUIDE.pdf) · [Research note](bcmp-k4-compressed-gs.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK4`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
