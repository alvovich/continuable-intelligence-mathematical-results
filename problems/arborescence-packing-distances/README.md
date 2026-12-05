# The largest exchange distance between unions of k arborescences

We close the gap between the bounds on shortest reconfiguration sequences for unions of $`k`$ arborescences, exactly as Kobayashi, Mahara and Schwarcz posed it: for all $`k\ge1`$ and $`p\ge0`$, the largest length of a shortest exchange sequence between two unions $`S,T`$ of $`k`$ arc-disjoint arborescences with $`|S\setminus T|=p`$ is $`2p-\lceil p/k\rceil`$, with a fixed root and with free roots. Their Section 9 gives an upper bound "slightly smaller than $`k|S\setminus T|`$" and examples of length $`\frac32|S\setminus T|`$, and says: "It will be interesting if we can close the gap between these bounds." The problem comes from a list of open problems drawn from the research literature; the second question of the same paragraph, finding a shortest sequence in polynomial time, is not addressed. [Source paper, §9](https://arxiv.org/abs/2304.13217v2)

## Result

Let $`D=(V,A)`$ be a finite digraph, parallel arcs allowed, and $`r\in V`$. An $`r`$-arborescence is an acyclic arc set with no arc into $`r`$ and exactly one arc into every other vertex. $`\mathcal F_{k,r}`$ is the family of arc sets that split into $`k`$ arc-disjoint $`r`$-arborescences, and $`\mathcal F_k`$ the family of those that split into $`k`$ arc-disjoint arborescences whose roots may differ. An exchange replaces one arc by another inside the family, and the distance of $`S`$ and $`T`$ is the least number of exchanges.

**Theorem.** Let $`k\ge1`$ and $`p\ge0`$. For every finite digraph $`D`$, every vertex $`r`$ and all $`S,T\in\mathcal F_{k,r}`$ with $`|S\setminus T|=p`$, the distance of $`S`$ and $`T`$ in $`\mathcal F_{k,r}`$ is at most

```math
2p-\left\lceil \frac pk\right\rceil ,
```

and for every $`k`$ and $`p`$ some pair has exactly this distance. The same holds for $`\mathcal F_k`$.

The value is $`p`$ for $`k=1`$, $`2p-1`$ for $`1\le p\le k`$, and at most $`(2-\frac1k)p`$, with equality exactly when $`k`$ divides $`p`$. For two arborescences it is $`\lfloor3p/2\rfloor`$: four exchanges always suffice for $`k=2`$ and $`p=3`$, and four are needed for some pair. The bound $`B(k,p)=\sum_{j=1}^p\min(j,k)`$ of Theorem 4.2 of the source is larger whenever $`k\ge2`$ and $`p\ge3`$.

## How the proof works

- **Edmonds' criterion and tight sets.** A set $`S`$ lies in $`\mathcal F_{k,r}`$ exactly when it has indegree $`0`$ at $`r`$, indegree $`k`$ elsewhere, and at least $`k`$ arcs entering every nonempty set of vertices without $`r`$ (Edmonds' theorem, cited, not read; the note proves it, following the argument of Lovász, cited, not read, and Lean checks that proof). Sets entered by exactly $`k`$ arcs are tight; tight sets that meet have tight intersection and union, and a single exchange $`S-a+f`$ stays in the family when every tight set containing $`f`$ contains $`a`$.
- **Blocked pairs force cycles.** Pair the arcs of $`S\setminus T`$ and $`T\setminus S`$ by their heads. If no single exchange $`S-e_i+f_j`$ is allowed, the smallest tight set $`X_i`$ containing $`f_i`$ contains some $`e_j`$, and a minimal closed set of indices carries a cyclic map $`\sigma`$; all pairs of that cycle can be exchanged at once. If the cycle uses every index, then $`p\le k`$, and one extra exchange with a common arc followed by a path of the cycle lowers the difference.
- **Counting.** An induction proves a sequence of length $`\ell`$ with an integer $`n`$ such that $`\ell+n\le2p`$ and $`p\le kn`$, so $`\ell\le2p-\lceil p/k\rceil`$. Free roots reduce to a fixed root by adding a new root $`\hat r`$ with $`k`$ arcs chosen by the indegree deficits, or by an exchange that changes an indegree.
- **Sharp examples.** For $`1\le q\le k`$ the digraph $`G(k,q)`$ on $`r,w,x_i,v_i`$ ($`i\in\mathbb Z/q`$) has arcs $`e_i:x_{i-1}\to v_i`$ and $`f_i:x_i\to v_i`$ besides fixed arcs; $`S`$ omits the $`f_i`$, $`T`$ omits the $`e_i`$. A cut argument shows that every member of the family contains $`e_i`$ or $`f_j`$ for $`i\ne j`$, so at most one head $`v_i`$ is changed by a single exchange, and the distance is $`2q-1`$. Gluing such digraphs at the root adds distances and differences, which gives every $`p`$.

For $`k=q=2`$, $`G(2,2)`$ is the digraph of Example 1.3 of the source (as we read its Figure 1), at difference $`2`$ and distance $`3`$; gluing it to $`G(2,1)`$ gives difference $`3`$ and distance $`4=\lfloor9/2\rfloor`$, while Theorem 4.2 of the source allows $`B(2,3)=5`$.

## Formal verification

Lean proves the theorem for a fixed root and for free roots, in every finite digraph with parallel arcs and loops, with the value written as $`2p-(p+k-1)/k`$ in natural division and also with the rational ceiling; the exact value $`\lfloor3p/2\rfloor`$ for $`k=2`$, the statement that four exchanges suffice for $`k=2`$, $`p=3`$ and are needed for some pair, and every lemma of the note, including Edmonds' criterion with the proof the note gives. Cited, not read: Edmonds' theorem on disjoint arborescences and the proof by growing an arborescence after Lovász; their bibliographic data are taken from the source. Cited from the literature, outside Lean: the bound of Theorem 4.2 and of the end of Section 5 of the source, its Example 1.3, and the length $`|S\setminus T|`$ for $`k=1`$ recalled in its Section 1.2; and the authors' earlier results, proved in their own Lean project: the product decomposition over strongly connected components, from which some definitions of the Lean project are taken, the polynomial-time algorithm for components of bounded size, and the distance $`|S\setminus T|`$ for simple digraphs whose components have at most $`k+1`$ vertices. Reading of the source: that the bound written in Lean is that of Theorem 4.2 and that the example in Lean is the digraph of Figure 1 of the source; the correspondence of several lemmas with Lemmas 2.2, 3.3, 3.6, 4.1, 3.12 and 5.1 of the source and of further steps with its Sections 3 and 5; and the agreement of the accepted journal manuscript with the arXiv version.

[Largest distance 2p − ⌈p/k⌉, fixed and free roots](lean/ArborescencePacking/Sharp.lean#L493 "ArborescencePacking.maximum") · [The value ⌊3p/2⌋ for two arborescences](lean/ArborescencePacking/Maximum.lean#L19 "ArborescencePacking.exact") · [Four exchanges suffice for k = 2, p = 3](lean/ArborescencePacking/Never.lean#L439 "ArborescencePacking.never")

[Guide](GUIDE.pdf) · [Research note](arborescence-packing-distances.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ArborescencePacking`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
