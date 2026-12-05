# The threshold for spurious solutions in a family of matrix completion problems

This Lean project accompanies the note "The threshold for spurious solutions in a family of matrix completion problems" by SOTA PROJECT. The conjecture is from H. Zhang, B. Yalcin, J. Lavaei and S. Sojoudi, arXiv:2204.02364, Section 3.3.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CompletionThreshold.lean`. The main theorem is `CompletionThreshold.main`, of type `CompletionThreshold.Statement`; the
definitions and the statement are in `CompletionThreshold/Statement.lean`. The second theorem is `CompletionThreshold.mainComplexity`, of type
`CompletionThreshold.StatementComplexity`, stated in `CompletionThreshold/StatementComplexity.lean`.

## Formal scope

`objective G S ε` is the objective function of the instance on `Fin n → ℝ`, `truth S` the vector `u*`, `G.IsMaximumIndepSet S` the condition on `S`.
`SecondOrderCritical f u` says that on every line through `u` the first derivative of `f` at `u` vanishes and the second derivative is nonnegative.
`Spurious S u` says that `u uᵀ` differs from `u* (u*)ᵀ`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CompletionThreshold.main`, `CompletionThreshold.below_of_spurious`, `CompletionThreshold.cubic_lt`, `CompletionThreshold.exists_threshold` |
| `lem:reduce` (a) | `CompletionThreshold.grad_eq`, `CompletionThreshold.first_eq`, `CompletionThreshold.deriv_energy_line`, `CompletionThreshold.objective_eq` |
| `lem:reduce` (b) | `CompletionThreshold.second_eq`, `CompletionThreshold.deriv_deriv_energy_line` |
| `lem:det` | `CompletionThreshold.det_identity`, `CompletionThreshold.theta_identity` |
| `prop:above` | `CompletionThreshold.below_of_critical`, `CompletionThreshold.two_values`, `CompletionThreshold.no_middle` |
| `lem:pair` | `CompletionThreshold.exists_pair`, `CompletionThreshold.exists_root` |
| `lem:local` | `CompletionThreshold.isLocalMin_of_second`, `CompletionThreshold.energy_line` |
| `prop:below` | `CompletionThreshold.exists_spurious`, `CompletionThreshold.exists_point`, `CompletionThreshold.form_ge`, `CompletionThreshold.binary_nonneg`, `CompletionThreshold.binary_pos`, `CompletionThreshold.exists_adj` |
| `thm:complexity` (a) | `CompletionThreshold.mainComplexity`, `CompletionThreshold.not_conjectureOne`, `CompletionThreshold.diag_no_spurious`, `CompletionThreshold.conjectureOne_of_lt`, `CompletionThreshold.hasSpuriousMin_of_lt` |
| `thm:complexity` (b) | `CompletionThreshold.mainComplexity`, `CompletionThreshold.example_no_spurious`, `CompletionThreshold.example_not_degenerate`, `CompletionThreshold.first_eq_zero` |

`ConjectureOne ε` is the assertion of Conjecture 1 of the source for the number `ε`; `Degenerate C b` says that the instance has a zero `u` with
`u uᵀ ≠ b bᵀ`.

In Lean the derivatives are those of the objective without the normalization constant; `objective_eq` and `secondOrderCritical_iff` connect them.

## Outside the Lean project

### Cited from the literature
* The remark after Theorem 1: the results of Zhang, Yalcin, Lavaei and Sojoudi on spurious local minima for even `m` and
  `ε < 1/(m+1)`, for odd `m ≥ 3` and `ε < 1/(13(m+1))`, and on their absence for `ε > 18/m`; their numerical thresholds for
  gradient descent; the restricted isometry constant `1/2` for `m = 2`; and that the reduction of Section 2 is their Lemma C.6.

### Reading of the source
* The remark after Theorem 8: the examples of Theorem 8 do not concern Theorem 4.4 of the source, a version with a smaller set
  of degenerate instances, a lower bound for the nonzero coordinates of `ũ*`, and a distance that also counts changes of `C`.

### Scope
* Other weights on `S`, for example the weights of regular graphs, and the number of spurious local minima are the next
  questions, stated in "Further questions".
