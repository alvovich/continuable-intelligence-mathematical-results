# The number of slides for k-path vertex covers of trees

This Lean project accompanies the note "The number of slides for k-path vertex covers of trees" by
SOTA PROJECT. The question is from D. A. Hoang, arXiv:2610.31261v1, Section 6.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TreeSlides.lean`.

| Module | Content |
| --- | --- |
| `TreeSlides.Statement` | k-path vertex covers, slides, routes, the three statements |
| `TreeSlides.ValveK` | the trees of valves, k >= 4 |
| `TreeSlides.ValveKRoute` | routes through the valves; the locks can be opened, k >= 4 |
| `TreeSlides.ValveKCount` | counting tokens: toll, closed gates, wall, k >= 4 |
| `TreeSlides.ValveKLower` | phases; the cubic lower bound, k >= 4 |
| `TreeSlides.Valve3` | the trees of valves, k = 3 |
| `TreeSlides.Valve3Route` | routes through the valves; the locks can be opened, k = 3 |
| `TreeSlides.Valve3Count` | counting tokens: toll, closed gates, wall, k = 3 |
| `TreeSlides.Valve3Lower` | phases; the cubic lower bound, k = 3 |
| `TreeSlides.Basic` | rooted trees, covers and slides in recursive form |
| `TreeSlides.Fill` | values, needs and the filling order |
| `TreeSlides.Packed` | canonical states: insertion, removal, normalization |
| `TreeSlides.Invariant` | states in which every vertex can be vacated |
| `TreeSlides.Reroot` | changing the root along an edge |
| `TreeSlides.Rooted` | changing the root along a path; the bound on rooted trees |
| `TreeSlides.Upper` | graphs that are trees; the cubic upper bound |
| `TreeSlides.Main` | the three theorems |
| `TreeSlides.Sanity` | agreement with the definitions of the source, instances, degenerate cases, models of the hypotheses |
| `TreeSlides.Exponent` | degrees of the trees; the exponent for every k >= 3 |
| `TreeSlides.Caterpillar` | the trees for k = 3 are caterpillars |

Labels such as `Node U3` in comments number the steps of the proof; the table below gives the
corresponding statements of the note.

## Formal scope

`TreeSlides.main` proves `Statement`: for every `k ≥ 3` it is not true that some constant `C` bounds
by `C * n ^ 2` the number of slides needed between any two reachable `k`-path vertex covers of any
tree on `n` vertices. The constant may depend on `k`, not on the tree or the pair.
`TreeSlides.Sanity.question_no` is the negation of the sentence of the source as one proposition.
`TreeSlides.mainCubic`: for every `k ≥ 3` and `p ≥ 1` a tree on at most `34 * k * p` vertices and a
reachable pair such that every sequence of slides between them has at least `p ^ 3` members.
`TreeSlides.mainUpper`: for every `k ≥ 2`, every finite tree and every reachable pair at most
`18 * n ^ 3` slides suffice. Reachability is the subject of the theorems; the reachability
characterization of the source is neither used nor proved.

In the rows of Sections 2 and 3 the declarations before the slash are for `k ≥ 4` and those after it for
`k = 3`; the rows `lem:safe` to `prop:lower` prove every assertion in both cases.

| Note | Lean declarations |
| --- | --- |
| `thm:lower` | `TreeSlides.ValveK.cubic_degree` (k >= 4), `TreeSlides.Valve3.cubic_degree` (k = 3); both in the form with `34 * k * p`: `TreeSlides.cubic_degree`, `TreeSlides.cubic_degree_three`, `TreeSlides.mainCubic`; the consequence `TreeSlides.main` |
| `thm:upper` | `TreeSlides.mainUpper` |
| `cor:exponent` | (a) `TreeSlides.least_exponent`; (b) `TreeSlides.least_exponent_uniform`; (c) `TreeSlides.real_exponent` (degrees at most 4), `TreeSlides.real_exponent_three` (k >= 4, degrees at most 3) |
| `cor:caterpillar` | `TreeSlides.Valve3.caterpillar`, `TreeSlides.cubic_caterpillar`, `TreeSlides.not_quadratic_caterpillar` |
| `lem:safe` | (a) `TreeSlides.ValveK.Safe.pvc`; (b) `TreeSlides.Valve3.Safe.pvc` |
| `lem:moves` | (a) `TreeSlides.ValveK.shove` / `TreeSlides.Valve3.shove`; (b) `TreeSlides.ValveK.shove` / `TreeSlides.Valve3.store`; (c) `TreeSlides.ValveK.move` / `TreeSlides.Valve3.carry`; (d) `TreeSlides.ValveK.pass` / `TreeSlides.Valve3.pass`; (e) `TreeSlides.ValveK.cross` / `TreeSlides.Valve3.cross` |
| `lem:reach` | `TreeSlides.ValveK.exists_open` / `TreeSlides.Valve3.exists_open`; steps `TreeSlides.ValveK.load` / `TreeSlides.Valve3.load`; `TreeSlides.ValveK.transfer` / `TreeSlides.Valve3.transfer`; `TreeSlides.ValveK.transfer_all` / `TreeSlides.Valve3.transfer_all`; `TreeSlides.ValveK.extract` / `TreeSlides.Valve3.extract`; `TreeSlides.ValveK.phase` / `TreeSlides.Valve3.phase` |
| `lem:F` | (F1) `TreeSlides.ValveK.one_le_zeta` / `TreeSlides.Valve3.one_le_zeta`, `TreeSlides.Valve3.one_le_alpha`; (F2) `TreeSlides.ValveK.one_le_alpha`, `TreeSlides.ValveK.one_le_zeta` / `TreeSlides.Valve3.three_le`; the consequences `TreeSlides.ValveK.base_le`, `TreeSlides.ValveK.rho_p_le`, `TreeSlides.ValveK.toll_free` / `TreeSlides.Valve3.base_le`, `TreeSlides.Valve3.rho_p_le`, `TreeSlides.Valve3.toll_free` |
| `lem:toll` | (a) `TreeSlides.ValveK.closed`, `TreeSlides.ValveK.beta_closed` / `TreeSlides.Valve3.closed`, `TreeSlides.Valve3.beta_closed`; (b) `TreeSlides.ValveK.toll` / `TreeSlides.Valve3.toll`; (c) `TreeSlides.ValveK.wall` / `TreeSlides.Valve3.wall` |
| `lem:start` | `TreeSlides.ValveK.N_X_rho`, `TreeSlides.ValveK.X_nums` / `TreeSlides.Valve3.N_X_rho`, `TreeSlides.Valve3.X_nums` |
| `lem:phase` | (a) `TreeSlides.ValveK.phase_wall` / `TreeSlides.Valve3.phase_wall`; (b) `TreeSlides.ValveK.exists_Gq` / `TreeSlides.Valve3.exists_Gq`; (c) `TreeSlides.ValveK.opened` / `TreeSlides.Valve3.opened` |
| `lem:dist` | `TreeSlides.ValveK.phase_dist`, `TreeSlides.ValveK.N_pos`, `TreeSlides.ValveK.pos_step` / `TreeSlides.Valve3.phase_dist`, `TreeSlides.Valve3.N_pos`, `TreeSlides.Valve3.pos_step` |
| `prop:lower` | `TreeSlides.ValveK.lower` / `TreeSlides.Valve3.lower` |
| `lem:cover` | (a) `TreeSlides.RT.ok_of_pvc`, `TreeSlides.RT.pvc_of_ok`, `TreeSlides.RT.ok_node`; (b) `TreeSlides.RT.W.lift` |
| `lem:filling` | (a) `TreeSlides.RT.adm_gs_iff`, `TreeSlides.RT.dd_le_sum`; (b) `TreeSlides.RT.exchange`; (c) `TreeSlides.RT.gs_restrict`; (d) `TreeSlides.RT.gs_full` |
| `lem:kan` | `TreeSlides.RT.Kan.spec`, `TreeSlides.RT.Sides.ok_of_mem`, `TreeSlides.RT.Sides.ok_of_adm` |
| `lem:insrem` | (a), (b) `TreeSlides.RT.ins_rem`; (c) `TreeSlides.RT.openRoot`; (d) `TreeSlides.RT.closeRoot` |
| `lem:norm` | `TreeSlides.RT.norm`, `TreeSlides.RT.norm_cnt'`, `TreeSlides.RT.norm_kan` |
| `lem:fat` | `TreeSlides.RT.NR.fat`, `TreeSlides.RT.fat.need_le`, `TreeSlides.RT.fat.tau_le`; steps (i) `TreeSlides.RT.fat.tau_le`, (ii) `TreeSlides.RT.fat_free`, (iii) `TreeSlides.RT.fat_of_conn` |
| `lem:free` | `TreeSlides.RT.NR.free` |
| `lem:reroot` | `TreeSlides.RT.reroot`; step (1) `TreeSlides.RT.reroot_fin`, `TreeSlides.RT.gs_short` |
| `lem:path` | `TreeSlides.RT.up`, `TreeSlides.RT.moveDown`, `TreeSlides.RT.moveDown'`, `TreeSlides.RT.chg_le` |
| `lem:last` | `TreeSlides.RT.exists_last`, `TreeSlides.RT.first_exit` |
| `prop:pack` | `TreeSlides.RT.pack` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `k`-PVC, slide, route, reachable | `TreeSlides.IsPVC`, `TreeSlides.Slide`, `TreeSlides.Route`, `TreeSlides.Reachable` |
| Section 1, caterpillars | `TreeSlides.IsCaterpillar` |
| Section 1, the forms of the bounds | `TreeSlides.QuadraticSuffices`, `TreeSlides.TreeBound`, `TreeSlides.FixedBound`, `TreeSlides.treeBound_iff`, `TreeSlides.quadraticSuffices_iff` |
| Section 2, the tree, its order and degrees | `TreeSlides.ValveK.G`, `TreeSlides.ValveK.isTree`, `TreeSlides.ValveK.card_VV`, `TreeSlides.ValveK.degree_le` / `TreeSlides.Valve3.G`, `TreeSlides.Valve3.isTree`, `TreeSlides.Valve3.card_VV`, `TreeSlides.Valve3.degree_le` |
| Section 2, closed sets, locks, the sets `X_t(f_L, f_R)` and `X` | `TreeSlides.ValveK.AllZ`, `TreeSlides.ValveK.sg`, `TreeSlides.ValveK.St`, `TreeSlides.ValveK.X` / `TreeSlides.Valve3.Core`, `TreeSlides.Valve3.AllZ`, `TreeSlides.Valve3.sg`, `TreeSlides.Valve3.St`, `TreeSlides.Valve3.X` |
| Section 3, `D_s(i, j)`, its parts and boundary, `B_s(i)` | `TreeSlides.ValveK.rho`, `TreeSlides.ValveK.rho_succ`, `TreeSlides.ValveK.rho_swap`, `TreeSlides.ValveK.rho_adj`, `TreeSlides.ValveK.rho_beta`, `TreeSlides.ValveK.beta` / `TreeSlides.Valve3.rho`, `TreeSlides.Valve3.rho_succ`, `TreeSlides.Valve3.rho_swap`, `TreeSlides.Valve3.rho_adj`, `TreeSlides.Valve3.rho_beta`, `TreeSlides.Valve3.beta` |
| Section 3, a route as a sequence of sets | `TreeSlides.ValveK.Tr`, `TreeSlides.ValveK.exists_Tr` / `TreeSlides.Valve3.Tr`, `TreeSlides.Valve3.exists_Tr` |
| Section 3, the numbers `e_s(i)`, phases, `Φ_s` | `TreeSlides.ValveK.ex`, `TreeSlides.ValveK.Gq`, `TreeSlides.ValveK.pos` / `TreeSlides.Valve3.ex`, `TreeSlides.Valve3.Gq`, `TreeSlides.Valve3.pos` |
| Section 4, rooted trees, size, `val`, fits, covers, slides, routes in a rooted tree | `TreeSlides.RT`, `TreeSlides.RT.size`, `TreeSlides.RT.val`, `TreeSlides.RT.Fits`, `TreeSlides.RT.ok`, `TreeSlides.RT.Step`, `TreeSlides.RT.W` |
| Section 4, independence of the root; a tree as a rooted tree | `TreeSlides.RT.Same`, `TreeSlides.RT.same_perm`, `TreeSlides.RT.same_flip`, `TreeSlides.RT.exists_root`, `TreeSlides.RT.exists_rt` |
| Section 4, `τ`, the order, `d`, `need`, `cap` | `TreeSlides.RT.tau_node`, `TreeSlides.RT.sl`, `TreeSlides.RT.dd`, `TreeSlides.RT.dd_eq_zero_iff`, `TreeSlides.RT.need_node`, `TreeSlides.RT.need_lt_size`, `TreeSlides.RT.cap_pos` |
| Section 4, admissible and free vectors, the filling | `TreeSlides.RT.adm`, `TreeSlides.RT.adm.mono`, `TreeSlides.RT.Free`, `TreeSlides.RT.seq`, `TreeSlides.RT.gs`, `TreeSlides.RT.gs_sum`, `TreeSlides.RT.gs_le_cap`, `TreeSlides.RT.gs_succ` |
| Section 5, canonical states, canonical children, nonrigid states | `TreeSlides.RT.Kan`, `TreeSlides.RT.Kan.unique`, `TreeSlides.RT.kan_perm`, `TreeSlides.RT.Sides`, `TreeSlides.RT.NR`, `TreeSlides.RT.NR.of_W`, `TreeSlides.RT.Same.NR` |
| Section 6, `ch(v, M')`, decreasing trees | `TreeSlides.RT.chg`, `TreeSlides.RT.Dec`, `TreeSlides.RT.exists_order`, `TreeSlides.RT.dec_plug`, `TreeSlides.RT.dec_plug_congr` |
| Section 7, slides in the children with the root occupied; the empty set; the bound on a rooted tree | `TreeSlides.RT.FW.kid`, `TreeSlides.RT.combine`, `TreeSlides.RT.kan_empty`, `TreeSlides.RT.bound` |

In Lean the valves are numbered from `0`, so valve `a` of the note is `a - 1` there; the side `R` is
`true` and `L` is `false`. In `ValveK`, `k = r + 4`; the labels are `.z`, `.q i` (the pendant path;
`q_a` is `.q 0`), `.x`, `.y` (the vertex `w_a` of the note) and `.h i` (the hair); `c i` are the
vertices of the centre. In `Valve3` the labels `0, ..., 6` are `z, q, q', x, h, y, w`, and `c 0, ..., c 3` are
`c_L, c, c_R, c'`. `N S (rho s j i)` is the number of tokens of `S` in `D_s(i, j)`. The excess of the note
is `N S (rho s j i) - (i + j)` for `k ≥ 4` and `N S (rho s j i) + 1 - 2 * (i + j)` for `k = 3`; the Lean
statements are written with `N`, so `ξ_s(i, j) ≥ i` reads `j + 2 * i ≤ N S (rho s j i)` and
`2 * j + 3 * i ≤ N S (rho s j i) + 1`. `Kan B t q S` says that `S` agrees with `K_q(t)` on
the vertices of `t`; `W B t m S S'` says that at most `m` slides in `t` lead from `S` to a set that
agrees with `S'` on `t`; `B` is `k - 2`. `TreeSlides.Sanity.cubic_instance` is, for every `k ≥ 3`, a tree on at most
`34 * k` vertices with a reachable pair of two different `k`-path vertex covers.

Not claimed in Lean:

* the two remarks (known results; what is taken from other sources);
* an algorithm or a running time: the upper bound is the existence of a short sequence of slides;
* the sharpness of the constants, their dependence on `k`; the lower bound for other orders than
  `(16 * k - 8) * p + (13 * k - 7)` (`k ≥ 4`) and `56 * p + 46` (`k = 3`);
* the lower bound for `k = 3` on trees of maximum degree three;
* other bounds on caterpillars for `k ≥ 4` or on other subclasses of trees; a criterion for reachability.
