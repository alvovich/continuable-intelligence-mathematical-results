# When the Chebyshev center of two quadratic constraints is a limit of regularizers

For linear maps `P` and `Λ` on a finite-dimensional real Hilbert space, the feasible set is
`K = {f : ‖P f‖ ≤ ε, ‖y - Λ f‖ ≤ η}`, and the regularizers are the minimizers of
`(1 - τ) ‖P f‖² + τ ‖y - Λ f‖²` with `0 < τ < 1`.

## Build

```sh
lake build
```

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:model` | `ChebyshevRegularization.Statement`, `ChebyshevRegularization.main`, `ChebyshevRegularization.exists_observation` |
| `thm:observation` | `ChebyshevRegularization.ObservationStatement`, `ChebyshevRegularization.observation_main`, `ChebyshevRegularization.exists_projection` |
| `prop:forms` | `ChebyshevRegularization.isScaledProjection_iff_normSq`, `ChebyshevRegularization.isScaledProjection_iff_comp_adjoint`, `ChebyshevRegularization.isScaledProjection_starProjection`, `ChebyshevRegularization.isScaledProjection_id` |
| `prop:positive` | `ChebyshevRegularization.recovers_of_scaled`, `ChebyshevRegularization.existsUnique_center`, `ChebyshevRegularization.regularizer_unique` |
| `prop:exchange` | `ChebyshevRegularization.feasible_exchange`, `ChebyshevRegularization.regularizers_exchange`, `ChebyshevRegularization.center_exchange`, `ChebyshevRegularization.feasible_smul_observation`, `ChebyshevRegularization.regularizers_smul_observation_eq` |
| `prop:endpoint` | `ChebyshevRegularization.line_feasible`, `ChebyshevRegularization.line_center`, `ChebyshevRegularization.line_not_regularizer`, `ChebyshevRegularization.line_comp_adjoint`, `ChebyshevRegularization.line_projection` |
| `prop:equal` | `ChebyshevRegularization.exists_observation_equal`, `ChebyshevRegularization.regularizers_smul_subset` |
| `prop:example` | `ChebyshevRegularization.plane_center`, `ChebyshevRegularization.plane_regularizers`, `ChebyshevRegularization.plane_not_mem`, `ChebyshevRegularization.planeΛ_comp_adjoint`, `ChebyshevRegularization.plane_ker`, `ChebyshevRegularization.plane_not_scaled`, `ChebyshevRegularization.mem_plane` |
| `lem:center` | `ChebyshevRegularization.IsChebyshevCenter.eq`, `ChebyshevRegularization.exists_isChebyshevCenter`, `ChebyshevRegularization.isChebyshevCenter_of_diameter`, `ChebyshevRegularization.feasible_isBounded`, `ChebyshevRegularization.ker_eq_bot_of_isBounded` |
| `lem:line` | `ChebyshevRegularization.center_on_line`, `ChebyshevRegularization.center_coord_nonneg`, `ChebyshevRegularization.center_on_segment`, `ChebyshevRegularization.exists_residual`, `ChebyshevRegularization.exists_three_parts` |
| `prop:slab` | `ChebyshevRegularization.exists_slab`, `ChebyshevRegularization.exists_eigenpair`, `ChebyshevRegularization.inner_eq_zero_of_regularizer` |
| Section 1, the paragraph after `prop:exchange`: the example of the TruReTuring dossier, its exchange and the center `(7/5, 1/5)` | `ChebyshevRegularization.swap_example`, `ChebyshevRegularization.swap_center`, `ChebyshevRegularization.swap_feasible_eq`, `ChebyshevRegularization.swap_regularizers_eq`, `ChebyshevRegularization.swap_regularizer_line`, `ChebyshevRegularization.swap_exchanged_line` |

## Outside the Lean project

### Cited from the literature
* Section 1: the open question of Foucart and Liao (Section 5 of arXiv:2310.09677) and their words on the conditions
  under which they settled the center; the negative answer and the two remaining questions of the TruReTuring dossier
  (11 October 2026); that the set (25) of Foucart and Liao has equal tolerances.
* The remark on the sources: Theorems 7 and 8 of Foucart and Liao (arXiv:2111.02601), the complex case of Beck and
  Eldar (cited, not read; as reported in Theorem 4 there), and the semidefinite bound for two hyperellipsoids of Foucart and Hengartner.

### Reading of the source
* The remark on the sources: that Theorem 7 of Foucart and Liao (arXiv:2111.02601), through the exchange of
  `prop:exchange`, also treats `Λ*Λ = Id`, `P ≠ Id` with `τ = 1` allowed, and that `prop:positive`, after the scaling
  of `prop:exchange`, therefore contains no new answer to the second quoted question and gives no formula for `τ`.
