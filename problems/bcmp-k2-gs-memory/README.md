# Eve needs exactly s+1 memory states in the three-priority game G_s

We prove, in a precise form stated by us, that for every $`s\ge1`$ Eve wins the game $`G_s`$ of Bojańczyk, Casares, Manthe and Parys with $`s+1`$ memory states and with no memory of at most $`s`$ states. The authors state without proof that Eve can win $`G_s`$ with $`s+1`$ memory states (a parenthesis in the text of their Proposition 41); we prove it, with the matching lower bound, which is their Lemma 42, proved here by an induction over the levels of $`G_s`$ inside $`G_s`$ itself. Their Conjecture 19, a finite memory bound computable from the numbers of states and priorities, is a statement about all prioritized Borel games; this theorem is about the family $`G_s`$. [Source paper: Proposition 41, Lemma 42 and the game G_s](https://arxiv.org/abs/2611.10136v1)

## Result

A prioritized game is played on positions $`(w,q)`$, where $`w`$ is a node of a tree with finitely many child directions and $`q`$ is a state from a finite set $`Q`$; each state belongs to Adam or to Eve, every edge moves to a child and carries a priority. Eve wins an infinite play when its branch lies in $`W_i`$, for $`i`$ the largest priority occurring infinitely often. A strategy of Eve with memory $`M`$ is an initial memory $`m_0`$, an update of the memory on every edge of both players, and a choice of edge at each position of Eve for each memory value.

**The game $`G_s`$** (as formalised from the source). Directions $`c_1,\dots,c_{2s}`$, ordered by index, and $`C_t=\{c_1,\dots,c_{2t}\}`$. States $`\hat q,q_1,\dots,q_s`$ (Adam) and $`p_1,\dots,p_s`$ (Eve); start $`(\varepsilon,\hat q)`$. At every node $`w`$ and level $`i\in\{1,\dots,s\}`$:

- from $`(w,\hat q)`$ Adam has the request $`r_i(w)`$ of level $`i`$: priority $`1`$, to $`(wc_{2i-1},p_i)`$;
- from $`(w,p_i)`$ Eve has two edges: priority $`2`$ to $`(wc_{2i},q_i)`$, and priority $`3`$ to $`(wc_1,q_i)`$;
- from $`(w,q_i)`$, for every $`d\in C_i`$, Adam has two edges of priority $`1`$: to $`(wd,q_i)`$ and to $`(wd,\hat q)`$.

The winning sets are $`W_1`$ = all branches, $`W_2=\emptyset`$, and $`W_3`$ = the branches whose largest direction occurring infinitely often is $`c_j`$ with $`j`$ even.

**Theorem.** For every $`s\ge1`$, in the game $`G_s`$: (1) the sets $`W_1,W_2,W_3`$ are Borel; (2) Eve wins with memory $`\{0,1,\dots,s\}`$; (3) for every finite set $`M`$ with $`|M|\le s`$, Eve does not win with memory $`M`$.

Hence the least size of a memory set with which Eve wins $`G_s`$ is exactly $`s+1`$. Since $`G_s`$ has $`2s+1`$ states and $`2s`$ directions, every function $`c`$ that bounds Eve's memory in all games with $`2s`$ directions, three priorities, Borel sets, $`W_1`$ full, $`W_2`$ empty and at most $`n`$ states that she wins satisfies $`c(2s+1)\ge s+1`$.

## How the proof works

- **Borel.** $`W_3`$ is the union over even $`j`$ of the branches in which $`c_j`$ occurs infinitely often and no larger direction does; "occurs infinitely often" is a countable intersection of countable unions of cylinders.
- **The pointer strategy, $`s+1`$ states.** Eve keeps $`\ell\in\{0,\dots,s\}`$, starting at $`0`$. At $`p_i`$ she answers with priority $`3`$ if $`\ell\ge i`$ and resets $`\ell:=0`$; otherwise she answers with priority $`2`$ and sets $`\ell:=i`$. Without priority $`3`$ the pointer only grows and grows at every priority-$`2`$ answer, so priority $`2`$ cannot be the largest one seen infinitely often. If priority $`3`$ recurs and the largest recurring direction were odd, $`c_{2J-1}`$, then after a late reset every priority-$`2`$ answer has level below $`J`$, so the pointer stays below $`J`$ and a request of level $`J`$ would be answered with the direction $`c_{2J}`$, which no longer occurs; so late requests have levels below $`J`$, the play then uses only $`c_1,\dots,c_{2J-2}`$, and $`c_{2J-1}`$ stops occurring, a contradiction.
- **Configurations and reach sets.** Against a fixed strategy $`S`$ of Eve with finite memory $`M`$, a configuration is a position with a memory value. $`R_b(c,u)`$ is the set of memory values with which Eve can stand at $`(u,\hat q)`$ after a path from $`c`$ that uses only the directions $`c_1,\dots,c_b`$.
- **A loop lemma.** If from every configuration of an invariant set some nonempty path returns to the set while emitting two marks, then $`S`$ has a consistent play that emits both marks infinitely often. This turns finite paths into losing plays.
- **The induction $`L(t)`$.** $`L(t)`$ says that from every reachable configuration at $`\hat q`$ some node $`u`$ has $`|R_{2t}(c,u)|\ge t+1`$. $`L(0)`$ is trivial. If $`L(i)`$ failed at a configuration $`c_b`$, Adam could first reach a node $`w_1`$ such that at every node $`w_1v`$ below it, $`v`$ a nonempty word over $`C_i`$, some memory value of $`R_{2i}(c_b,w_1v)`$ makes Eve answer the request of level $`i`$ with priority $`3`$ (otherwise a loop of priority-$`2`$ answers loses for her, as $`W_2=\emptyset`$); then $`L(i-1)`$ and the cap $`|R_{2i}|\le i`$ show that the same memory values are reachable inside the smaller direction set, and a loop of requests of level $`i`$ answered with priority $`3`$ makes $`c_{2i-1}`$ the largest recurring direction, which is odd.
- **The bound.** $`L(s)`$ at the initial configuration gives $`s+1`$ distinct memory values in $`M`$, so $`|M|\ge s+1`$.

For $`s=2`$ and an Adam who requests level $`2`$ and then level $`1`$, each time returning to $`\hat q`$ by the direction $`c_1`$, the pointer strategy answers the request of level $`2`$ with priority $`2`$ and direction $`c_4`$ (pointer $`0\to2`$), and the request of level $`1`$ with priority $`3`$ and direction $`c_1`$ (pointer $`2\to0`$). The branch repeats $`c_3c_4c_1c_1c_1c_1`$: priority $`3`$ recurs and the largest recurring direction is $`c_4`$, which is even, so Eve wins.

## Formal verification

Lean proves the theorem for every $`s\ge1`$ in the form above, with $`G_s`$ as in the source, and the corollaries: the least memory bound of $`G_s`$ is $`s+1`$, $`G_s`$ lies in the class of games with $`2s`$ directions, at most $`2s+1`$ states, three priorities, $`W_1`$ full and $`W_2`$ empty, and every memory bound $`c`$ for that class satisfies $`c(2s+1)\ge s+1`$. Every numbered lemma of the two directions is proved, including the loop lemma and the induction $`L(t)`$. Cited from the source and outside Lean: the wording of Definitions 1 and 18, Conjecture 19 (stated in Lean as a proposition, not asserted), Proposition 41, the description and formal definition of $`G_s`$, the parenthesis "(Actually, Eve can win using $`s+1`$ memory states.)", Lemma 42 and the authors' proof of it through a copy of $`G_{s-1}`$, the simulation on the binary tree, and the content of the authors' ancillary Lean files.

[Eve needs exactly s + 1 memory states in G_s](lean/BCMPK2/Main.lean#L19 "BCMPK2.main") · [The pointer strategy with s + 1 states wins](lean/BCMPK2/Upper.lean#L262 "BCMPK2.upper") · [No memory of at most s states wins](lean/BCMPK2/Lower.lean#L399 "BCMPK2.lower") · [The least memory bound of G_s is s + 1](lean/BCMPK2/Class.lean#L40 "BCMPK2.isLeast_memoryBound")

[Guide](GUIDE.pdf) · [Research note](bcmp-k2-gs-memory.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK2`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
