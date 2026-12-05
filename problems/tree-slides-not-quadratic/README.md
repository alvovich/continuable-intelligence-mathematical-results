# Cubic slide distances for k-path vertex covers of trees

We answer the question of D. A. Hoang exactly as he posed it: for no fixed $`k\ge3`$ do $`O(n^2)`$ token slides suffice between reachable $`k`$-path vertex covers of trees with $`n`$ vertices. For every $`k\ge3`$ and $`p\ge1`$ there are a tree with at most $`34kp`$ vertices and a reachable pair that needs at least $`p^3`$ slides, while $`18n^3`$ slides suffice for every $`k\ge2`$ on every tree, so for each $`k\ge3`$ the least exponent is $`3`$. The problem comes from a list of open problems drawn from the research literature; the question is read in Section 6 of Hoang's paper, which writes: "It remains open whether $`O(n^2)`$ slides suffice for every fixed $`k\geq 3`$." [Source paper, §6](https://arxiv.org/abs/2610.31261v1)

## Result

Let $`k\ge2`$. A $`k`$-path vertex cover ($`k`$-PVC) of a graph is a set $`S`$ of vertices that meets every path on $`k`$ vertices; its vertices carry tokens. A slide replaces a $`k`$-PVC $`S`$ by a $`k`$-PVC $`S-u+v`$, where $`uv`$ is an edge, $`u\in S`$ and $`v\notin S`$. A route is a sequence of $`k`$-PVCs in which consecutive members differ by a slide, its length is the number of slides, and $`Y`$ is reachable from $`X`$ if a route leads from $`X`$ to $`Y`$.

**Theorem 1.** Let $`k\ge3`$ and $`p\ge1`$. There are a tree with $`n`$ vertices and two $`k`$-PVCs $`X,Y`$ of it such that $`Y`$ is reachable from $`X`$ and every route from $`X`$ to $`Y`$ has length at least

```math
p^3\ \ge\ \Bigl(\frac{n}{34k}\Bigr)^3 .
```

Here $`n=(16k-8)p+13k-7`$ and all degrees are at most three if $`k\ge4`$; $`n=56p+46`$ and all degrees are at most four if $`k=3`$, and then the tree is a caterpillar. Consequently, for no fixed $`k\ge3`$ is there a constant $`C`$ such that any two reachable $`k`$-PVCs of any tree with $`n`$ vertices are joined by a route of length at most $`Cn^2`$; for $`k=3`$ this already fails on caterpillars.

**Theorem 2.** Let $`k\ge2`$, let $`T`$ be a tree with $`n`$ vertices, and let $`X,Y`$ be $`k`$-PVCs of $`T`$ with $`Y`$ reachable from $`X`$. Then a route from $`X`$ to $`Y`$ of length at most $`18n^3`$ exists.

**Corollary.** For each $`k\ge3`$, the least natural $`d`$ for which some constant $`C`$ bounds the slide distance of all reachable pairs of $`k`$-PVCs of trees by $`Cn^d`$ is $`3`$; the same holds for bounds with one constant for all $`k\ge2`$, and no real exponent $`e<3`$ works even on trees of maximum degree at most four (three, if $`k\ge4`$).

The constant $`C`$ may depend on $`k`$, but not on the tree or the pair. For $`k=2`$, where covers are complements of independent sets, Demaine et al. proved an $`O(n^2)`$ bound on trees, so the threshold $`k\ge3`$ is where the exponent changes.

## How the proof works

- **Valves.** The tree $`T_K`$ has a centre with two ends $`c_L,c_R`$ and, on each side, a chain of $`K`$ valves. Valve $`a`$ has a vertex $`z_a`$ with a pendant path on $`k-1`$ vertices ending at $`q_a`$, and a cell $`A_a`$ with an edge $`x_aw_a`$ and a hair of $`k-3`$ vertices at $`x_a`$; $`z_a`$ is joined to $`x_a`$ and to $`w_{a-1}`$ (for $`k=3`$ the gadgets are smaller, with leaves). For $`k\ge4`$ a set is a $`k`$-PVC once every $`z_a`$ is occupied (for $`k=3`$ also every $`y_a`$ and the middle vertex $`c`$ of the centre), and short explicit slide sequences load a valve (a token on $`q_a`$), hide a token on $`x_a`$ or carry a token across the centre.
- **Locks open one after another.** Lock $`q`$ is valve $`m+q`$ on the side $`L`$ for odd $`q`$ and $`R`$ for even $`q`$. The start $`X`$ loads valves $`1,\dots,m+1`$ on the side $`R`$ and hides one token in each lock. Moving the loaded tokens from side to side and extracting the hidden ones reaches a set $`Y`$ in which lock $`p+1`$ is open, so $`Y`$ is reachable from $`X`$.
- **Every valve takes a toll.** For a part of the tree around the centre, the excess is its number of tokens minus the number the covering condition requires there. Every $`Z_a`$ must hold a token, and an empty $`z_a`$ forces an extra token into $`Z_a`$ and the cell before it. The excess can change only through the two boundary vertices, and an induction shows that lock $`q+1`$ stays shut until lock $`q`$ has been open.
- **Phases cost slides.** Opening lock $`q`$ forces a state "in phase $`q`$", described by three token counts. The potential $`\Phi_s`$, the sum of $`\min(a,p)`$ over the tokens in valves $`a`$ of one side, changes by at most one per slide and drops by at least $`p(m+q-2p)`$ between phase $`q`$ and phase $`q+1`$. With $`m=3p`$ and $`K=4p+3`$, opening lock $`p+1`$ therefore costs at least $`p\cdot p\cdot p=p^3`$ slides.
- **The upper bound.** Root the tree and define recursively the need of every subtree and canonical states $`K_q(t)`$ through a fixed filling order of the children. If some vertex is occupied in every reachable set, the problem splits into the branches at that vertex. Otherwise every vertex can be vacated, and an induction that roots the tree at the last vertex to be vacated, normalizes the children by single exchanges and moves the root back along a path brings any such set to the canonical state with the same number of tokens in at most $`9n^3`$ slides; $`X`$ and $`Y`$ meet there.

For $`k=3`$ and $`p=1`$ the tree has $`56+46=102=34\cdot3\cdot1`$ vertices; for $`p=2`$ it has $`158\le204`$ vertices, and every route between the two covers has at least $`8`$ slides. Within one valve for $`k=3`$, the two slides $`z_1\to x_1`$ and $`c_R\to z_1`$ hide a token on $`x_1`$, and the intermediate set is a $`3`$-PVC because $`q_1`$, $`x_1`$, $`c_R`$, $`y_1`$ and $`c`$ are occupied while $`z_1`$ is empty.

## Formal verification

Lean defines $`k`$-PVCs, slides, routes and reachability on finite simple graphs and proves the statement that for every $`k\ge3`$ no constant $`C`$ gives the bound $`C n^2`$, the cubic lower bound with at most $`34kp`$ vertices, and the bound $`18n^3`$ for every $`k\ge2`$ and every finite tree. It also proves the least exponent, the caterpillar form for $`k=3`$, the degree bounds, and every numbered lemma of the note, those about valves and locks once for $`k\ge4`$ and once for $`k=3`$. The upper bound asserts existence of a short route; no algorithm or running time is claimed. The note's account of known results (Hoang's reachability algorithm and route length, the $`k=2`$ results of Demaine et al., paths and caterpillars) and of what it takes from Hoang's paper (the notion of a rigid token, the slide test of his Lemma 2.1, the recurrence behind the needs) lies outside Lean.

[No quadratic bound for any fixed k ≥ 3](lean/TreeSlides/Main.lean#L29 "TreeSlides.main") · [Cubic lower bound on trees with at most 34kp vertices](lean/TreeSlides/Main.lean#L14 "TreeSlides.mainCubic") · [At most 18n³ slides on every tree](lean/TreeSlides/Main.lean#L45 "TreeSlides.mainUpper") · [The least exponent is three](lean/TreeSlides/Exponent.lean#L310 "TreeSlides.least_exponent")

[Guide](GUIDE.pdf) · [Research note](tree-slides-not-quadratic.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TreeSlides`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
