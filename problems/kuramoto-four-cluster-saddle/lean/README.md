# kuramoto-four-cluster-saddle

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `KuramotoFourCluster.lean`. The main theorem is `KuramotoFourCluster.main`, of type
`KuramotoFourCluster.Statement`; the definitions and the statement are in `KuramotoFourCluster/Statement.lean`.

## Formal scope

The statement is ours: an exact theorem in our setting, toward the next question stated in the note (Lebesgue measure zero of W(θ*) for every graph); the question of Remark 1 is claimed for minimum degree at least 0.717n − 1 in arXiv:2612.02130, conditional on the certificates of Theorems 2 and 3 of arXiv:2611.40684 (cited from the literature, not checked in Lean). The question is the dynamical version of the 3/4 theorem of arXiv:2608.20010 (Remark 1: the
negative gradient flow synchronizes from almost every initial condition), whose remaining piece in arXiv:2608.20010 is the exactly
clustered case. `Statement` is the algebraic core of that case; it contains no differential equation and no
statement of measure.

For every graph `G` on `Fin n` and every partition `B : Fin n → ZMod 4` whose quarter-turn configuration
`θ_v = π B(v) / 2` satisfies the source's conditions of order one (`IsEquilibrium`) and two
(`IsSecondOrder`), with `m = pairCount G B 0 1` and `A = s₂ - s₀`, `C = s₁ - s₃`, `D = s₀ + s₂ - s₁ - s₃`:

1. there are no edges between opposite clusters, the four numbers of edges between consecutive clusters are
   equal to `m` (Lemma 2 of the note, by the argument of the proof of Lemma 11 of arXiv:2608.20010), and `energy G (rigid B s) = 4m + 4m sin(A/2) sin(C/2) sin(D/2)` for all `s`;
2. `energy G (rigid B s) - 4m - (m/2) A C D = O(‖s‖⁴)` as `s → 0`;
3. `A`, `C`, `D` are linearly independent and vanish on `(1, 1, 1, 1)`;
4. in every three-dimensional real inner product space, for three linearly independent linear forms, every
   critical point `u` of `p = l₀ l₁ l₂` on the unit sphere with `p(u) ≥ 0` has a unit tangent direction with
   negative second derivative of `p` along the great circle, and the critical points of `p` form a finite set
   of isolated points (Definition 1.1 of arXiv:2511.23268v2, second bullet, and tameness).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `KuramotoFourCluster.Statement`, `KuramotoFourCluster.main`, `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.taylor_clause`, `KuramotoFourCluster.forms_clause`, `KuramotoFourCluster.sphere_clause` |
| `lem:structure` | `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.sum_adj_fiber`, `KuramotoFourCluster.second_order_test`, `KuramotoFourCluster.equilibrium_balance`, `KuramotoFourCluster.pairCount_symm` |
| `lem:sin` | `KuramotoFourCluster.sum_sin_four_of_sum_zero`, `KuramotoFourCluster.sum_cube_four_of_sum_zero` |
| `prop:sphere` | `KuramotoFourCluster.sphere_clause`, `KuramotoFourCluster.weakly_strict`, `KuramotoFourCluster.zero_case`, `KuramotoFourCluster.pairs_zero`, `KuramotoFourCluster.crit_inj`, `KuramotoFourCluster.amgm_step`, `KuramotoFourCluster.sphereCrit_finite`, `KuramotoFourCluster.isolated_of_finite` |

| Clause | Lean declarations |
| --- | --- |
| `Statement` | `KuramotoFourCluster.main` |
| clause 1 | `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.energy_rigid_eq`, `KuramotoFourCluster.sum_adj_fiber`, `KuramotoFourCluster.second_order_test`, `KuramotoFourCluster.equilibrium_balance`, `KuramotoFourCluster.pairCount_symm`, `KuramotoFourCluster.sum_sin_four_of_sum_zero` |
| clause 2 | `KuramotoFourCluster.taylor_clause`, `KuramotoFourCluster.sin_sub_self_le`, `KuramotoFourCluster.prod_sin_sub_le` |
| clause 3 | `KuramotoFourCluster.forms_clause` |
| clause 4 | `KuramotoFourCluster.sphere_clause`, `KuramotoFourCluster.weakly_strict`, `KuramotoFourCluster.zero_case`, `KuramotoFourCluster.pairs_zero`, `KuramotoFourCluster.sphereCrit_finite`, `KuramotoFourCluster.crit_inj`, `KuramotoFourCluster.amgm_step`, `KuramotoFourCluster.isolated_of_finite` |
| derivatives along great circles | `KuramotoFourCluster.deriv_alongCircle_zero`, `KuramotoFourCluster.deriv_deriv_alongCircle_zero`, `KuramotoFourCluster.dP_eq_of_crit` |
| `Σ d_j³ = −3ACD` for `d_j = s_{j+1} − s_j` (cubic identity) | `KuramotoFourCluster.sum_cube_four_of_sum_zero` |
| checks | `KuramotoFourCluster.const_rigid`, `KuramotoFourCluster.cycle_isEquilibrium`, `KuramotoFourCluster.cycle_isSecondOrder`, `KuramotoFourCluster.cycle_pairCount`, `KuramotoFourCluster.cycle_escape`, `KuramotoFourCluster.main_witness` |

Not claimed in Lean:

* that the exactly clustered point is a tamed weakly strict saddle of the energy on the torus `Tⁿ` ([sketch] it is
  not: the rotation direction is a critical point of `p` with `p = 0` and Morse index `0`), the centre-manifold reduction, the invariance of the
  rigid torus, any statement about the measure of stable sets, and the dynamical theorem itself;
* the Hessian at the exactly clustered point (block Laplacians; [sketch] kernel of dimension four for minimum degree at least (3/4 − η)n, η < 1/28);
* the number of critical points of `p` ([sketch] fourteen, as in arXiv:2612.02130 Appendix D; only finiteness is proved);
* Theorem 1 of arXiv:2608.20010 and Theorems 1.3, 1.5, 1.6 of arXiv:2511.23268v2;
* Theorem 1 of arXiv:2612.02130 (almost-everywhere synchronization at minimum degree >= 0.717n - 1), conditional on the
  certificates of Theorems 2 and 3 of arXiv:2611.40684.

## Reading of the source

* The identity of clause 1 (written with `x = (A/2, -C/2, -D/2)`), the cubic of clause 2 and the critical points of `p`
  behind clause 4 (six axis points, one point in each octant, for every positive definite metric) appear in Sec. III and
  Appendix D of arXiv:2612.02130, posted on 1 December 2026; the Lean proof dates from 26 November 2026, and the two were
  obtained independently (remark "sources").
