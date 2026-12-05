# The worst-case error of one relatively inexact gradient step at the best stepsize

This Lean project accompanies the note "The worst-case error of one relatively inexact gradient step
at the best stepsize" by SOTA PROJECT. The question is from P. Vernimmen and
F. Glineur, arXiv:2506.17145v2, end of Section 2.4 and Section 4.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `InexactGradient.lean`. The main theorem is `InexactGradient.main`, of type
`InexactGradient.Statement`; the definitions and the statement are in
`InexactGradient/Statement.lean`.

## Formal scope

An instance is a convex differentiable function `f` on `EuclideanSpace ℝ (Fin n)` with an
`L`-Lipschitz gradient and a minimizer, a point `x` and a direction `d` with
`‖d - ∇f(x)‖ ≤ δ ‖∇f(x)‖`; the step is `x₁ = x - (h / L) d`. `DecreaseBound L δ h C` and
`GapBound L δ h C` say that `‖∇f(x₁)‖² / L ≤ C (f(x) - f(x₁))`, respectively
`≤ C (f(x) - min f)`, for all instances in all dimensions. `IsBestStep` says that the least constant
at one stepsize is smaller than every valid constant at every other nonnegative stepsize. `IsWorst`
says that the least constant of one of the two criteria is attained with `∇f(x₁) ≠ 0`.

The displayed condition of the source, `⟪d - ∇f(x), ∇f(x)⟫ = 0` at the best stepsize, is false for
every `0 < δ < 1` and every worst case. The condition `⟪d - ∇f(x), d⟫ = 0`, which the vector
displayed in the source satisfies, holds for the worst cases at the best stepsize and at no other
stepsize in `(0, 2 / (1 + δ))`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `InexactGradient.main` |
| `lem:vector` | `InexactGradient.displayed_vector` |
| `lem:nonzero` | `InexactGradient.IsWorst.grad_ne_zero` |
| `prop:direction` | `InexactGradient.worst_at_best`, `InexactGradient.inner_of_orthogonal` |
| `prop:param` | `InexactGradient.isCubicStep_iff_param`, `InexactGradient.IsCubicStep.unique` |
| `lem:outer` | `InexactGradient.left_bound`, `InexactGradient.right_bound` |
| `lem:middle` | `InexactGradient.middle_bound`, `InexactGradient.middle_equality` |
| `lem:zhao` | `InexactGradient.zhao_param`, `InexactGradient.cubic_param` |
| `lem:regime` (a) | `InexactGradient.Param.left_lt`, `InexactGradient.range_bounds`, `InexactGradient.hOf_lt_iff`, `InexactGradient.hOf_left`, `InexactGradient.right_end`, `InexactGradient.Param.right_lt` |
| `lem:regime` (b) | `InexactGradient.F_lt_iff`, `InexactGradient.F_left`, `InexactGradient.F_right`, `InexactGradient.F_add_pos`, `InexactGradient.exists_param` |
| `lem:regime` (c) | `InexactGradient.rho_sub` |
| `lem:model` | `InexactGradient.model_worst` |
| `lem:admissible` | `InexactGradient.admissible_iff`, `InexactGradient.excess_eq`, `InexactGradient.hasDerivAt_excess`, `InexactGradient.admissible_right`, `InexactGradient.not_admissible_right` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, instances and valid numbers | `InexactGradient.SmoothConvex`, `InexactGradient.IsInstance`, `InexactGradient.DecreaseBound`, `InexactGradient.GapBound` |
| Section 2, best stepsize, worst cases, Gram matrix, the number `h_*` | `InexactGradient.IsBestStep`, `InexactGradient.IsWorst`, `InexactGradient.gram`, `InexactGradient.IsCubicStep` |
| Section 3, the inequalities of one step | `InexactGradient.SmoothConvex.two_point`, `InexactGradient.SmoothConvex.gap`, `InexactGradient.step_of_instance`, `InexactGradient.criteria` |
| Sections 3 and 4, `h(u)`, `ρ(u)`, `F(u)` | `InexactGradient.hOf`, `InexactGradient.rho`, `InexactGradient.F` |
| Section 4, the number `y` | `InexactGradient.exists_y`, `InexactGradient.root_y` |
| Section 5, the function and its instances | `InexactGradient.model`, `InexactGradient.smoothConvex_model`, `InexactGradient.model_instance`, `InexactGradient.attains_left`, `InexactGradient.attains_middle`, `InexactGradient.attains_right` |
| Sections 5 and 6, the least valid numbers | `InexactGradient.isLeast_decrease`, `InexactGradient.isLeast_gap` |
| Section 6, the three regimes together, the best stepsize | `InexactGradient.regime`, `InexactGradient.rho_left`, `InexactGradient.rho_right`, `InexactGradient.best_decrease`, `InexactGradient.best_gap` |
| Section 7, the parameter `t = 1 / (1 + λ)` | `InexactGradient.param_t` |

`InexactGradient.exists_smoothConvex`, `InexactGradient.isInstance_exact`,
`InexactGradient.exists_worst`, `InexactGradient.main_witness` and `InexactGradient.worst_witness`
are checks of the definitions.

## Outside the Lean project

### Cited from the literature
* The rates and upper bounds of the three regimes (Theorem 2.3 of the source of the question) and the univariate worst-case
  functions of the outer regimes (its Theorem 2.4), in the remark on the literature.
* Conjecture 2.6 of the source, on the tightness of the middle regime, proved by J. Zhao (arXiv:2610.00156v1), and his Remark
  4.3 on the terms that vanish for equality in the middle regime, in the remark on the literature.
* The formula `t²(2 - t)/(-t² + 3t - 1)` with `(2t - 1)² = δ² t³` and the uniqueness of the best stepsize for the gap criterion,
  attributed to M. M. Hassan (Zenodo 23539836, script for Corollary 4.9), in the remark on the literature; its identity with
  `h_*` is `param_t`.

### Reading of the source
* The middle-regime certificate is, in another parameter, the one of J. Zhao, Section 4, and the extremal function is a
  normalized form of his (Section 2.1); the multipliers of the outer regimes are those of the source of the question.
* That the criterion `τ₁` of the archive of M. M. Hassan is `C̃/4` with `C̃` the constant of the gap criterion, that the article
  to which the archive belongs was not read, and that the question of orthogonality was not found in the work of Zhao or in the
  archive of Hassan, in the remark on the literature.

### Scope
* The worst cases at the ends `h = 0` and `h = 2 / (1 + δ)` of the range of the source are the next question (at `h = 0` the
  step does not depend on the direction); the best stepsize is compared with every `h ≥ 0`.
* Worst cases in dimension one, and more than one step, are further questions.

### Argued in the note
* The remark after `lem:admissible` (Section 7), that the admissibility of the step vector at larger stepsizes explains why `d`,
  and not `∇f(x)`, appears in part (c) of `thm:main`.
