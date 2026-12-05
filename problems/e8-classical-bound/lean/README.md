# The classical bound of the E8 Bell matrix

This Lean project accompanies the note "The classical bound of the E8 Bell matrix" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `EightBound.lean`. The main theorem is `EightBound.main`, of type
`EightBound.Statement`; the definitions and the statement are in `EightBound/Statement.lean`.

## Formal scope

This answers, as posed, the sentence of arXiv:2611.22893v1, Section 5, that asks for the exact classical bound
of the matrix based on the `E₈` root system. `Statement` has no hypotheses on the matrix, which is
`P - (13/6) I` with the Gram matrix `P` of the 120 unit vectors of the lines. It says: signs give at
most `3052/3`, some signs attain it, unit vectors of any `ℝ^d` give at most `1540`, the lines are unit
vectors and attain `1540` in dimension 8, and the ratio of the two suprema is `165/109`.
`EightBound.six_F` (in `Sanity.lean`) says that `6 (P - (13/6) I)` has the diagonal `-7` and the other
entries `0, ±3`.

What the kernel evaluates (`decide +kernel`, no `native_decide`):

* the tables of `Tables.lean` (coefficients of the 120 roots, Cartan matrix, reflections, coordinates),
  each used property in `Checks.lean`, with the sums over the 120 roots `sum_lab`, `sum_cz_even`,
  `sum_ht`, `root_frame`, and the degrees of the eight nodes of the Dynkin diagram (`degree`);
* `EightBound.sum_levi`: a sum over the roots for each of the eight maximal subsystems (one node of the
  diagram is removed);
* the two exceptional vectors of values (`tau_exc₁`, `tau_exc₂`, `pr_exc₁`, `pr_exc₂`, `special₁`,
  `special₂` in `Upper.lean`) and the two sign vectors that attain the bound (`signs_eq` in
  `Parity.lean`);
* that the index `Fin 120` lists all lines and that the roots have norm 8 (`Vectors.lean`), the order
  of the pairs (`fst_lt_snd` in `Tables.lean`);
* `EightBound.halfSpin_prod` and the entries in `Sanity.lean`, for the checks of the definitions only.

No labellings of the diagram, sets of nodes, sign vectors, order ideals or vectors of values are
enumerated. The labels are found by argument: a node with the label three has no neighbour with the
label zero (`no_zero_neighbour`), so it has three neighbours with the label three
(`three_neighbours`), which the diagram does not allow (`no_three`). For at least two nodes with a
positive label the bound follows from the count of pairs of roots (`sum_pairs`) and the
Cauchy-Schwarz inequality in the span of the remaining simple roots (`rank_B`). That sums of roots
with the product `-1` are roots (`exists_add`) is an induction on the height; there is no table of
sums. The maximum over the vectors of values is used as an existence statement for a finite nonempty
set.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `EightBound.main`, `EightBound.classical_le`, `EightBound.classical_attained`, `EightBound.classical_eq`, `EightBound.vectorValue_eq` |
| `lem:value` | `EightBound.value_int`, `EightBound.signs_even`, `EightBound.sum_cz_even` |
| `lem:flip` | `EightBound.g_update`, `EightBound.tau_update` |
| `lem:labels` | `EightBound.node`, `EightBound.pr_tau` |
| `lem:neighbours` | `EightBound.no_zero_neighbour`, `EightBound.g_flip_two` |
| `lem:nothree` | `EightBound.no_three`, `EightBound.three_neighbours`, `EightBound.simple_of_three`, `EightBound.two_pr`, `EightBound.degree` (the lemma as printed is the composition of `EightBound.simple_of_three` and `EightBound.no_three` inside `EightBound.good_of_dominant`) |
| `lem:height` | `EightBound.g_dominant`, `EightBound.B_sum_roots` |
| `lem:pairs` | `EightBound.sum_pairs`, `EightBound.card_pairs`, `EightBound.exists_add`, `EightBound.B_values` |
| `lem:rank` | `EightBound.rank_le`, `EightBound.sq_sum_le`, `EightBound.rank_B` |
| `prop:rank` | `EightBound.g_le_of_rank` |
| `prop:good` | `EightBound.good`, `EightBound.Good`, `EightBound.Special`, `EightBound.good_of_dominant`, `EightBound.flip_le`, `EightBound.sum_levi`, `EightBound.special₁`, `EightBound.special₂` |
| `prop:all` | `EightBound.signs_le` |
| `prop:vector` | `EightBound.frame`, `EightBound.vector_le`, `EightBound.vector_lines` |
| Section 1, the definitions | `EightBound.Line`, `EightBound.line`, `EightBound.F`, `EightBound.classical`, `EightBound.vectorValue`, `EightBound.Statement`, `EightBound.six_F` |
| Section 2, roots and signs | `EightBound.cf`, `EightBound.cart`, `EightBound.tau`, `EightBound.g`, `EightBound.B`, `EightBound.sum_ht`, `EightBound.root_idx` |
| Section 3, reflections and labels | `EightBound.refl_cz`, `EightBound.g_act`, `EightBound.height_act`, `EightBound.levi` |

## Outside the Lean project

### Cited from the literature
* The remark on the source: the sentence of arXiv:2611.22893v1, Section 5; Table I of arXiv:2409.03739v4, where the
  matrix `P - λ I` with `λ = 13/6` has the ratio `165/109`, marked as heuristic; the larger lower bound for `K_G(8)`
  due to Davie and Reeds (cited, not read; as printed in Table I of arXiv:2609.35399v1).
* The claim `L_1(U_120) = 6104` with a Lean 4 proof in the public repository of J. Butler,
  grothendieck-constant-certificates (MIT licence; first commit with the claim 3b92bef, 26 November 2026) (remark after
  the proof of `thm:main`).

### Reading of the source
* That the entries of the published file U120.txt of the repository of arXiv:2611.22893v1 agree with `6P - 13I` up
  to the order and the signs of the lines (checked entry by entry with a computer program; remark on the source).
* The dates set side by side in the remark after the proof of `thm:main`: the first commit of Butler's repository with the
  claim (26 November 2026) and the kernel check of `thm:main` (24 November 2026).

### Argued in the note
* The remark on the source: `thm:main` shows that this matrix certifies the bound `K_G(8) ≥ 165/109` for the
  Grothendieck constant of order 8.
* The remark after the proof of `thm:main`: in the two special cases at the end of the proof of `prop:good` the
  remaining simple roots span subsystems of type `A_4 + A_3` and `A_6 + A_1`, and the 22 lines at which the two
  optimal sign vectors differ are the positive roots of a subsystem `A_6 + A_1`.
