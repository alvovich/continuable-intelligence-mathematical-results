# Reachable predecessors for progress consistency

Bouyer, Fijalkow, Randour and Vandenhove give a comparable-pair test for progress consistency of memory in reachability games. This result reduces the number of queries needed to verify a given memory table. The source's broader complexity question concerns finding such a table.

Order states of a finite reachability automaton by inclusion of their winning continuation languages, identifying states with the same language after the normalization in the guide. For a memory value $`s`$, consider the fiber of states reachable together with $`s`$. Suppose every nonempty strict lower part of a state in its fiber has a greatest element $`b_s(q)`$. Progress consistency fails exactly when some non-goal state $`q`$ admits a word that returns the memory to $`s`$, takes $`b_s(q)`$ to $`q`$, and fixes $`q`$.

In a totally ordered fiber with $`k\ge 1`$ non-goal states, the test uses $`k-1`$ predecessor queries in place of $`k(k-1)/2`$ pair queries. Each query is a reachability test in a finite product graph, and a witness yields an explicit losing lasso.

## Why the same word detects the predecessor

Let $`\delta`$ update the objective state and $`\alpha`$ update memory. Acceptance is absorbing. If $`L(p)`$ is the language of infinite streams with a prefix reaching acceptance from $`p`$, then $`vx\in L(p)`$ exactly when $`x\in L(\delta(p,v))`$. Reading any fixed finite word therefore preserves inclusion of winning languages.

The original lasso criterion uses a reachable lower state $`p`$ and a strictly greater nonaccepting state $`q`$. A memory loop $`w`$ takes $`p`$ to $`q`$ and fixes $`q`$. Since the pair consisting of the memory value and $`p`$ is reachable, following $`w`$ also makes $`q`$ reachable at that same memory value. Monotonicity now squeezes the updated predecessor between two copies of $`q`$.

```math
q=\delta(p,w)\preceq\delta(b_s(q),w)\preceq\delta(q,w)=q.
```

Distinct residuals give equality of states. Conversely, a predecessor witness is already a valid lower-state witness. An example in the research note shows why the test needs adjacency within each fiber. The global residuals occur in the order $`0\prec1\prec2`$, yet only $`0`$ and $`2`$ occur in one fiber. A single letter sends $`0`$ to $`2`$ and fixes $`2`$ there.

## Algorithm and formal scope

Ordinary reachability in $`M\times Q`$ computes each fiber. For every retained pair $`(s,q)`$, search $`M\times Q\times Q`$ from $`(s,b_s(q),q)`$ to $`(s,q,q)`$, updating all coordinates by the same letter. A path and a prefix reaching the lower endpoint explicitly produce a losing ultimately periodic input.

Lean also checks the normalization. Mark states whose winning language is universal as accepting, then quotient by equality of finite right languages. This preserves winning streams and progress consistency. Given a residual-inclusion decision procedure, the formalized test verifies a supplied memory table. The query counts alone give no complexity bound for the source's synthesis problem. [Bouyer et al., Lemma 25 and §6.2](https://arxiv.org/abs/2210.09703v2)

[Guide](GUIDE.pdf) · [Research note](reachable-predecessors.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Equivalence between progress consistency and the predecessor test](lean/ProgressFibers/Basic.lean#L415).

The default build target is `ProgressFibers`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
