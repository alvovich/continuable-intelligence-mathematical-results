# Winning with k memory states and the residual index of a winning strategy

We prove, in a precise form stated by us, that for every game on a tree-like arena with the strategies and memory of Bojańczyk, Casares, Manthe and Parys, with directions, states and edge labels of arbitrary types and an arbitrary winning condition, for every player and every $`k\in\mathbb N`$, the player wins with at most $`k`$ memory states if and only if the player has a winning strategy $`\sigma`$ that has at most $`k`$ distinct residuals at every position. The residual $`\sigma|_h`$ is what $`\sigma`$ plays after the history $`h`$, on every continuation of $`h`$; so the memory needed to win is read off a single winning strategy, with no memory structure given in advance. Bojańczyk, Casares, Manthe and Parys define these games and strategies with memory, and ask in their Conjecture 19 whether one of the players always wins with finite memory bounded by a computable function of the numbers of states and priorities; on the binary-tree games with three priorities, $`W_1`$ full and $`W_2`$ empty, the theorem turns the question of such a bound into an equivalent question on residual indices, and it does not decide Conjecture 19. We found no equal statement in the sources read and searched (4 December 2026). [Source paper: Definition 10, Section 4.1 and Conjecture 19](https://arxiv.org/abs/2611.10136v1)

## Result

**Games.** Let $`D`$, $`Q`$, $`\Lambda`$ be arbitrary types. A position is a pair $`(v,q)`$ of a word $`v\in D^*`$ and a state $`q\in Q`$. A tree-like arena has edges with labels in $`\Lambda`$, each from a position $`(v,q)`$ to a child position $`(vd,p)`$; every position has an outgoing edge, belongs to Adam or to Eve, and play starts at an initial position $`v_0`$. A history is a finite path of edges from $`v_0`$, $`\mathrm{end}(h)`$ its last position ($`v_0`$ for the empty history), and a play an infinite path from $`v_0`$. A game is such an arena with a set of plays won by Eve; Adam wins the others.

**Strategies and memory.** A strategy $`\sigma`$ of a player $`P`$ chooses, after every finite list of edges $`h`$ ending at a position of $`P`$, an edge $`\sigma(h)`$ leaving $`\mathrm{end}(h)`$; it is winning if $`P`$ wins every play that follows it. A strategy with memory $`M`$ is a triple $`(m_0,\delta,s)`$: an initial state $`m_0\in M`$, an update $`\delta\colon M\times\text{edges}\to M`$ that reads the edges of both players, and a choice $`s(m,v)`$ of an edge leaving $`v`$; after $`h`$ it plays $`s(\delta^*(m_0,h),\mathrm{end}(h))`$. The player wins with at most $`k`$ memory states if some strategy with a finite memory set $`M`$, $`|M|\le k`$, is winning.

**Residuals.** A $`\sigma`$-history is a history in which every edge leaving a position of $`P`$ is the one $`\sigma`$ chooses on the edges before it. The residual of $`\sigma`$ after $`h`$ is the partial function

```math
\sigma|_h(g)=\sigma(hg)\qquad\text{for every path $g$ from $\mathrm{end}(h)$ that ends at a position of $P$,}
```

undefined on all other lists. The continuations $`g`$ include those on which $`P`$ deviates from $`\sigma`$. The residual index $`\iota_\sigma(v)\in\mathbb N\cup\{\infty\}`$ is the number of distinct residuals $`\sigma|_h`$ over the $`\sigma`$-histories $`h`$ with $`\mathrm{end}(h)=v`$.

**Theorem 3 (residual index).** For all types $`D,Q,\Lambda`$, every game $`G`$ on a tree-like arena with directions $`D`$, states $`Q`$ and labels $`\Lambda`$, every player $`P`$ and every $`k\in\mathbb N`$: $`P`$ wins $`G`$ with at most $`k`$ memory states if and only if $`P`$ has a winning strategy $`\sigma`$ with $`\iota_\sigma(v)\le k`$ at every position $`v`$.

**Corollary 4.** For every game $`G`$ and every player $`P`$, in $`\mathbb N\cup\{\infty\}`$,

```math
\inf\{k\in\mathbb N:\ P\text{ wins }G\text{ with at most }k\text{ memory states}\}
=\inf_{\sigma\text{ winning for }P}\ \sup_{v}\ \iota_\sigma(v),
```

with $`\inf\emptyset=\infty`$. At $`k=0`$ both sides of the theorem are false for every game (Proposition 5): a memory set contains $`m_0`$, and the empty history makes $`\iota_\sigma(v_0)\ge1`$. A position reached by no $`\sigma`$-history has index $`0`$, so "at every position" needs no reachability condition.

## How the proof works

- **Memory bounds the residuals (Lemma 6, Proposition 7).** For a strategy $`S`$ with memory, $`\delta^*(m_0,hg)=\delta^*(\delta^*(m_0,h),g)`$ and $`\mathrm{end}(hg)`$ is the end of $`g`$ read from $`\mathrm{end}(h)`$. So the residual of $`S`$ after $`h`$ depends only on the pair $`(\mathrm{end}(h),\delta^*(m_0,h))`$, and at each position there are at most $`|M|`$ residuals. Le Roux and Pauly define the strategy $`s^h`$ after a history and observe that it is finite-memory when $`s`$ is, starting the implementation from the memory reached after $`h`$ (Definition 1 and Observation 2, Item 4 of [arXiv:1602.08912v2](https://arxiv.org/abs/1602.08912v2)); in our reading, Lemma 6 uses the same restart of the memory.
- **Residuals move by a shift (Lemma 8).** For an edge $`e`$ leaving $`\mathrm{end}(h)`$, the residual after $`he`$ is $`\mathrm{shift}_e(\sigma|_h)`$, the function $`g\mapsto\sigma|_h(eg)`$ on paths $`g`$ from the target of $`e`$. And $`\sigma|_h(\varepsilon)=\sigma(h)`$ on the empty continuation when $`\mathrm{end}(h)`$ belongs to $`P`$ (Lemma 12).
- **The memory is the code of the current residual (Definition 11).** If $`\iota_\sigma(v)\le k`$ everywhere, choose injections $`J_v`$ of the residuals at $`v`$ into $`\{0,\dots,k-1\}`$. The strategy $`S_\sigma`$ with memory $`\{0,\dots,k-1\}`$ starts at the code of $`\sigma|_\varepsilon`$; on an edge $`e`$ from $`v`$ to $`t`$ it decodes the residual at $`v`$, shifts it by $`e`$ and encodes the result at $`t`$; at a position of $`P`$ it plays what the decoded residual plays on the empty continuation, and a fixed edge where nothing decodes.
- **The invariant (Lemma 13, Proposition 14).** Along every play that follows $`S_\sigma`$, by induction on $`n`$, the first $`n`$ edges form a $`\sigma`$-history and the memory after them is the code of their residual; so every move of $`S_\sigma`$ is the move of $`\sigma`$, every such play follows $`\sigma`$, and $`P`$ wins it.
- **The corollaries.** Corollary 4 is the two directions read in $`\mathbb N\cup\{\infty\}`$. On the class $`\mathcal G_{\mathrm{alt}}(n)`$ of binary-tree games of Definition 18 of the source with three priorities, at most $`n`$ states, Borel sets, $`W_1`$ full and $`W_2`$ empty, Proposition 15 states: there is a computable $`c\colon\mathbb N\to\mathbb N`$ such that, for every $`n`$, Eve wins every game of $`\mathcal G_{\mathrm{alt}}(n)`$ that she wins with at most $`c(n)`$ memory states, if and only if there is a computable $`c`$ such that, for every $`n`$, every game of $`\mathcal G_{\mathrm{alt}}(n)`$ that Eve wins has a winning strategy of Eve with residual index at most $`c(n)`$ at every position.

## Formal verification

Lean proves Theorem 3 for all types $`D`$, $`Q`$, $`\Lambda`$, every game, every player and every $`k`$, Corollary 4 as an equality in $`\mathbb N\cup\{\infty\}`$, Proposition 5, every lemma of the proof with the construction of Definition 11, Proposition 15 with the question of a computable bound stated as a proposition and not asserted, and the unnumbered sentences of the note that are ours (residuals at one position are equal if and only if they agree on every continuation from it; index $`0`$ off the $`\sigma`$-histories; $`\iota_\sigma(v_0)\ge1`$; history-independent residuals for a memory set with at most one element). The cardinal arithmetic of Lemma 10 is used from Mathlib. Cited and outside Lean, read in the originals: Definition 10, the sentences on strategies, strategies with memory, finite-memory and memoryless strategies of Section 4.1, Conjecture 19 and Remark 20 of Bojańczyk, Casares, Manthe and Parys (arXiv:2611.10136v1), with their Definition 1, Item 1 and Definition 18; Definition 1 and Observation 2, Item 4 of Le Roux and Pauly (arXiv:1602.08912v2). Reading of the sources, outside Lean: that the game module formalises Definitions 1, 10 and 18 and Section 4.1 of arXiv:2611.10136v1; Definition 10 speaks of a directed graph, and the games here are on the tree-like arenas of its Definition 1, Item 1, with the finiteness of $`\Lambda`$ not imposed; a strategy is a function on every finite list of edges ending at a position of the player, and its values off histories are never consulted; winning means that every play from the initial position that follows the strategy is won; strategies with memory are defined for either player, with an update that reads the edges of both; "uses at most $`c_{n,k}`$ memory states" means a finite memory set of at most that size; and that Lemma 6 uses the same restart of the memory as the proof of Observation 2, Item 4 of Le Roux and Pauly. Argued in the note: nothing outside Lean.

[Theorem 3: k memory states iff a winning strategy with residual index at most k](lean/BCMPK8/Backward.lean#L221 "BCMPK8.main") · [Corollary 4: least memory as an infimum of largest residual indices](lean/BCMPK8/Consequences.lean#L23 "BCMPK8.leastMemory_eq") · [Proposition 14: the strategy with memory built from the residuals](lean/BCMPK8/Backward.lean#L209 "BCMPK8.backward") · [Proposition 15: the computable bound on G_alt(n) in terms of residual indices](lean/BCMPK8/Consequences.lean#L56 "BCMPK8.questionO1_iff")

[Guide](GUIDE.pdf) · [Research note](bcmp-k8-residual-index.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK8`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
