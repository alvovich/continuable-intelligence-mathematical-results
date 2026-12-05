# The largest exchange distance between unions of k arborescences

This Lean project accompanies the note "The largest exchange distance between unions of k
arborescences" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ArborescencePacking.lean`. The main theorem is `ArborescencePacking.maximum`, of
type `ArborescencePacking.StatementMaximum`; the definitions and the statements are in
`ArborescencePacking/Statement.lean`.

## Modules

* `ArborescencePacking.Statement`: definitions and statements
* `ArborescencePacking.Bridges`: reachability form, cut condition, root conventions, exchange graph,
  trivial lower bound
* `ArborescencePacking.Sanity`: Example 1.3 of arXiv:2304.13217v2 with distance three, a pair at
  distance one, parallel arcs and `|S \ T| = 3`
* `ArborescencePacking.Edmonds`: submodularity of the cut, Edmonds' theorem in both directions
* `ArborescencePacking.TwoCycle`: tight sets and the two-cycle of the auxiliary digraph for `k = 2`
* `ArborescencePacking.Never`: a separate proof of the upper bound for `k = 2`: `within_two`,
  `never`
* `ArborescencePacking.Gluing`: digraphs glued at the root; distances add; `attained_two`, `four`
* `ArborescencePacking.Maximum`: `exact`: the maximum `⌊3p/2⌋` for `k = 2`
* `ArborescencePacking.Simultaneous`: simultaneous exchanges along chordless cycles and paths, every
  `k`
* `ArborescencePacking.GeneralK`: `within_k`: at most `2p - ⌈p/k⌉` exchanges with a fixed root
* `ArborescencePacking.FreeRoots`: free states by indegrees and inner arcs; `withinFree_k`: the same
  bound
* `ArborescencePacking.General`: `general`, and models of the hypotheses of the main theorems
* `ArborescencePacking.Sharp`: digraphs at distance `2q - 1`; `maximum`: the exact value `2p -
  ⌈p/k⌉` for every `k`
* `ArborescencePacking.Extras`: the size of the value, the comparison with Theorem 4.2 of the
  source, free roots for `k = 2`, distances in glued digraphs, Example 1.3 as a case of the sharp
  digraphs

## Formal scope

A digraph is a `Multidigraph V A`: arcs are elements of `A` with a tail and a head in `V`, so parallel
arcs are distinct; loops are admitted and lie in no arborescence (`Multidigraph.no_loop`).
`rootedFamily k r` is the family `F_{k,r}` and `freeFamily k` the family `F_k`; the partition into
arborescences is not part of a member. `HasSequence 𝓕 S T l` says that `S` and `T` are joined by `l`
exchanges inside `𝓕`, and `IsDistance 𝓕 S T n` that `n` is the least such number. Intermediate sets
may use any arc of the digraph. `Within k p n` says that in every finite digraph every pair of
`F_{k,r}` with `|S \ T| = p` is joined by at most `n` exchanges; `Attained k p n` says that some pair
in some finite digraph has `|S \ T| = p` and distance exactly `n`. `WithinFree` and `AttainedFree`
say the same for `F_k`. The value is written `2 * p - (p + k - 1) / k` with natural division;
`maximum_ceil` is the same statement with the rational ceiling. Vertex and arc types are finite
types in `Type` in these statements.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ArborescencePacking.maximum`, `ArborescencePacking.maximum_ceil`, `ArborescencePacking.isGreatest_distance`, `ArborescencePacking.isGreatest_distance_free` |
| `cor:two` | `ArborescencePacking.exact`, `ArborescencePacking.never`, `ArborescencePacking.four`, `ArborescencePacking.exact_free`, `ArborescencePacking.three_free`, `ArborescencePacking.isGreatest_distance_two` |
| `lem:edmonds` | `ArborescencePacking.Multidigraph.mem_rootedFamily_iff`, `ArborescencePacking.Multidigraph.exists_growth_arc`, `ArborescencePacking.Multidigraph.exists_arborescence_cut`, `ArborescencePacking.Multidigraph.rooted_cut`, `ArborescencePacking.Multidigraph.rooted_indegree` |
| `lem:tight` | `ArborescencePacking.Multidigraph.TightK.uncross` |
| `lem:swap` | `ArborescencePacking.Multidigraph.exchange_mem`, `ArborescencePacking.Multidigraph.swap_mem_k` |
| `lem:aux` | `ArborescencePacking.Multidigraph.exists_auxiliary`, `ArborescencePacking.Multidigraph.exists_minTightK`, `ArborescencePacking.Multidigraph.exists_entering` |
| `lem:absorb` | `ArborescencePacking.Multidigraph.MinTightK.absorb` |
| `lem:cycle` | `ArborescencePacking.minimal_cycle`, `ArborescencePacking.Multidigraph.exists_auxiliary`, `ArborescencePacking.exists_minimal_cycle` (for the relation that the i-th set contains the j-th arc), `ArborescencePacking.Multidigraph.MinTightK.cycle_mem` |
| `lem:whole` | `ArborescencePacking.whole_cycle_path`, `ArborescencePacking.Multidigraph.MinTightK.card_le`, `ArborescencePacking.Multidigraph.MinTightK.exists_common` |
| `lem:path` | `ArborescencePacking.whole_cycle_path`, `ArborescencePacking.exists_path`, `ArborescencePacking.Multidigraph.MinTightK.path_mem` |
| `lem:drop` | `ArborescencePacking.Multidigraph.drop_k` |
| `lem:free` | `ArborescencePacking.Multidigraph.mem_freeFamily_iff`, `ArborescencePacking.Multidigraph.addRoot_state`, `ArborescencePacking.Multidigraph.addRoot_mem`, `ArborescencePacking.Multidigraph.freeCond_of_mem` |
| `lem:root` | `ArborescencePacking.Multidigraph.exists_root_exchange` |
| `lem:sharp` | `ArborescencePacking.Sharp.distance`, `ArborescencePacking.Sharp.S_mem`, `ArborescencePacking.Sharp.T_mem`, `ArborescencePacking.Sharp.card_S_sdiff_T`, `ArborescencePacking.Sharp.blocked`, `ArborescencePacking.Sharp.lower` |
| `lem:glue` | `ArborescencePacking.Multidigraph.glue_rootedFamily`, `ArborescencePacking.glue_isDistance`, `ArborescencePacking.Multidigraph.glue_isArborescence`, `ArborescencePacking.HasSequence.split`, `ArborescencePacking.HasSequence.prod` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, digraphs, arborescences, the two families | `ArborescencePacking.Multidigraph`, `ArborescencePacking.Multidigraph.Acyclic`, `ArborescencePacking.Multidigraph.indegree`, `ArborescencePacking.Multidigraph.IsArborescence`, `ArborescencePacking.Multidigraph.rootedFamily`, `ArborescencePacking.Multidigraph.freeFamily` |
| Section 1, exchanges, sequences, distance | `ArborescencePacking.Exchange`, `ArborescencePacking.HasSequence`, `ArborescencePacking.IsDistance`, `ArborescencePacking.isDistance_iff_dist` |
| Section 1, the statements | `ArborescencePacking.Within`, `ArborescencePacking.Attained`, `ArborescencePacking.WithinFree`, `ArborescencePacking.AttainedFree` |
| Section 1, the ceiling, the value for `k = 1` and for `1 ≤ p ≤ k` | `ArborescencePacking.ceil_eq`, `ArborescencePacking.value_add`, `ArborescencePacking.value_one`, `ArborescencePacking.value_small` |
| Section 1, the bound `(2 - 1/k) p` and its equality case | `ArborescencePacking.value_ratio` |
| Section 1, comparison with `B(k, p)` | `ArborescencePacking.sourceBound`, `ArborescencePacking.value_le_sourceBound` |
| Section 2, equations (1) and (2) | `ArborescencePacking.Multidigraph.cut_inter_add_cut_union`, `ArborescencePacking.Multidigraph.cut_add_inner` |
| Section 2, every vertex is reached from the root | `ArborescencePacking.Multidigraph.IsArborescence.reaches` |
| Section 3, the numbering of the two differences | `ArborescencePacking.Multidigraph.exists_pairing_k` |
| Section 3, the sets `X_i` | `ArborescencePacking.Multidigraph.MinTightK` |
| Section 3, equation (4) in the proof of Lemma `lem:absorb` | `ArborescencePacking.Multidigraph.add_tight`, `ArborescencePacking.Multidigraph.MinTightK.inter_cut` |
| Section 3, the unions `Y_i` | `ArborescencePacking.Multidigraph.MinTightK.others`, `ArborescencePacking.Multidigraph.MinTightK.tail_notMem` |
| Section 3, the upper bound | `ArborescencePacking.exists_sequence_k`, `ArborescencePacking.within_k`, `ArborescencePacking.Multidigraph.rooted_card` |
| Section 4, the digraph with an added root | `ArborescencePacking.Multidigraph.addRoot` |
| Section 4, arcs of an arborescence inside a set | `ArborescencePacking.Multidigraph.IsArborescence.inner_lt` |
| Section 4, supermodularity of the number of inner arcs | `ArborescencePacking.Multidigraph.inner_supermodular` |
| Section 4, the upper bound | `ArborescencePacking.exists_sequence_free`, `ArborescencePacking.withinFree_k` |
| Section 5, the digraph `G(k, q)` and its two sets | `ArborescencePacking.Sharp.D`, `ArborescencePacking.Sharp.S`, `ArborescencePacking.Sharp.T` |
| Section 5, `G(2, 2)` is the digraph of Example 1.3 | `ArborescencePacking.Sharp.example_iso`, `ArborescencePacking.Sanity.ex`, `ArborescencePacking.Sanity.ex_distance_three` |
| Section 5, glued digraphs | `ArborescencePacking.Multidigraph.glue`, `ArborescencePacking.Attained.add` |
| Section 5, the lower bounds | `ArborescencePacking.attained_zero`, `ArborescencePacking.attained_k`, `ArborescencePacking.Attained.free` |
| Section 5, arcs into the root turned into loops | `ArborescencePacking.Multidigraph.closeRoot`, `ArborescencePacking.Multidigraph.closeRoot_freeFamily`, `ArborescencePacking.Multidigraph.no_loop` |

The `k` arborescences of the two sets of `G(k, q)` are indexed by `ZMod q ⊕ Fin (k - q)`.
`StatementGeneral` is the upper half of `StatementMaximum` and is proved by `general`. For `k = 2` and
`p = 3`, `never` and `four` prove `StatementNever` and `StatementFour`, and `not_attained` refutes
`StatementAttained`.

## Outside the Lean project

### Cited from the literature
* The results of Kobayashi, Mahara and Schwarcz quoted in the remark of Section 6: the bound of their Theorem 4.2 and of the end
  of their Section 5, their Example 1.3, and the length `|S \ T|` for `k = 1` recalled in their Section 1.2.
* The results of our earlier work [SO] ("Exchange distances for unions of arborescences"), proved in its own Lean project, quoted
  in the remark of Section 6:
  the product decomposition over strongly connected components, the polynomial-time algorithm for components of bounded size, and
  the distance `|S \ T|` for simple digraphs whose components have at most `k + 1` vertices.
* Edmonds' theorem on disjoint arborescences (Lemma 3, cited, not read) and the proof by growing an arborescence after
  Lovász (cited, not read); their bibliographic data are taken from arXiv:2304.13217v2. Lemma 3 itself is proved in Lean
  (`ArborescencePacking.Edmonds`).

### Reading of the source
* That `sourceBound` is the bound of Theorem 4.2 of arXiv:2304.13217v2 and that `Sanity.ex` is the digraph of Figure 1 there
  (Example 1.3, read from the figure).
* The correspondences in the remark of Section 6: the lemmas of the note that correspond to Lemmas 2.2, 3.3, 3.6, 4.1, 3.12 and
  5.1 of the source, the sets `X_i` and the relation taken from its Section 3, Section 4 following its Section 5, the comparison of
  the exchange along a dicycle, the reading of the combination of copies as the gluing of Lemma 15, and the agreement of the
  accepted journal manuscript with the arXiv version.

### Scope
* Finding a shortest sequence, or any sequence, in polynomial time is the next question, stated in "Further questions".
* Whether the largest distance `2p - ceil(p/k)` is attained within simple digraphs, and the distance in a given digraph other
  than those of Section 5, are the next question.
* Other pairs of matroids are the next question, stated in "Further questions".
