# Two conjectures on two-colour Rado numbers of three-term equations

This Lean project accompanies the note "Two conjectures on two-colour Rado numbers of three-term
equations" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TwoColourRado.lean`; the definitions and the statements are in
`TwoColourRado/Statement.lean`.

## Formal scope

`Forces a c N` says that every colouring of the natural numbers with two colours has a solution of
`x + a y = c z` in one colour with `1 ≤ x, y, z ≤ N`; `IsRadoNumber a c R` says that `R` is the least
such `N`.

| Note | Lean declarations |
| --- | --- |
| `thm:square` | `TwoColourRado.main_square`, `TwoColourRado.StatementSquare`, `TwoColourRado.value_eq` |
| `thm:product` | `TwoColourRado.main_product`, `TwoColourRado.StatementProduct` |
| `lem:product` | `TwoColourRado.not_forces_product` |
| `lem:lower` | `TwoColourRado.not_forces_square`, `TwoColourRado.lower_arith` |
| `lem:upper` | `TwoColourRado.forces_square`, `TwoColourRado.not_free` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the pair `a = 14`, `b = 7` | `TwoColourRado.product_example` |
| Section 1, remark: the degenerate equation `x + y = z` | `TwoColourRado.degenerate` |
| Section 1, abstract: the smallest member of the family | `TwoColourRado.family_min` |
| Section 1, the form of the solutions | `TwoColourRado.solution_iff` |
| Section 3, the parameters | `TwoColourRado.param_floor`, `TwoColourRado.Param`, `TwoColourRado.param_exists` |
| Section 3, the step along the numbers | `TwoColourRado.Change`, `TwoColourRado.Change.step`, `TwoColourRado.Change.up` |
| Section 3, the paragraphs of the proof | `TwoColourRado.not_both`, `TwoColourRado.change_facts`, `TwoColourRado.no_change_true`, `TwoColourRado.blue_block`, `TwoColourRado.no_change_false`, `TwoColourRado.not_red_zero`, `TwoColourRado.not_blue_zero` |

Not claimed in Lean: statements about the literature.
