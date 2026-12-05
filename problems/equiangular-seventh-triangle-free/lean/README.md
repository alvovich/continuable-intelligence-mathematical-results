# equiangular-seventh-triangle-free

The case `k = 3` of the conjecture "Balla's conjecture for 1/α is odd" (C. Ge, S. Liu,
arXiv:2606.29392v1, Conjecture 5.1; after I. Balla, arXiv:2110.15842v5, Conjecture 1.7), for the
configurations whose graph of negative pairs in some Perron switching has no triangle.

## Build

```sh
lake build
```

## Formal scope

`EquiangularSeventh.Statement`: for all natural numbers `n`, `d` and all
`v : Fin n → EuclideanSpace ℝ (Fin d)` such that every `v i` is a unit vector and
`⟪v i, v j⟫ ∈ {1/7, -1/7}` for `i ≠ j` (`IsCode v`), if there are signs `σ i ∈ {1, -1}` such that
the switched code `σ • v` is a Perron switching (`PerronCode`: the form `z ↦ ‖∑ z_i σ_i v_i‖²` has a
nonnegative maximiser on the unit sphere of `ℝ^n`) and the graph of the pairs `i ≠ j` with
`⟪σ_i v_i, σ_j v_j⟫ = -1/7` has no triangle (Mathlib's `CliqueFree 3`), then
`n ≤ max 1128 (4 * (d - 1) / 3)` (natural-number subtraction and division).
`EquiangularSeventh.main : Statement` proves it.

The theorem proves a part of the conjecture. The conjecture asks for the bound for every `k ≥ 1` and every set of
equiangular lines; the theorem gives `k = 3` and the configurations of the class above. The class is defined in this
work; the sources do not name it. The case `k = 3` without the class condition is the first further
question of the note. The constants are those of the conjecture at `k = 3`
(`EquiangularSeventh.rung_constants`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `EquiangularSeventh.Statement`, `EquiangularSeventh.IsCode`, `EquiangularSeventh.negGraph`, `EquiangularSeventh.PerronCode`, `EquiangularSeventh.main`, `EquiangularSeventh.Unconnected.rung_statement`, `EquiangularSeventh.Unconnected.perron_rung_tf` |
| `prop:sat` | `EquiangularSeventh.statement_hyps`, `EquiangularSeventh.main_witness`, `EquiangularSeventh.Unconnected.rung_statement_hyps`, `EquiangularSeventh.Unconnected.wv`, `EquiangularSeventh.Unconnected.perron_of_pos`, `EquiangularSeventh.exists_perron_switching`, `EquiangularSeventh.rung_constants` |
| `lem:gram` | `EquiangularSeventh.GramBridge.Qm`, `EquiangularSeventh.GramBridge.quad_Qm`, `EquiangularSeventh.GramBridge.kerMat`, `EquiangularSeventh.GramBridge.gram_eq`, `EquiangularSeventh.GramBridge.hQ_of_code`, `EquiangularSeventh.GramBridge.card_le_dim_add`, `EquiangularSeventh.GramBridge.finrank_kerQ_le` |
| `lem:perron` | `EquiangularSeventh.GramBridge.exists_max`, `EquiangularSeventh.GramBridge.eig_of_max`, `EquiangularSeventh.GramBridge.lam_ge`, `EquiangularSeventh.GramBridge.perron_switch`, `EquiangularSeventh.GramBridge.balla`, `EquiangularSeventh.GramBridge.balla_raw` |
| `lem:degree` | `EquiangularSeventh.GramBridge.adj_eig`, `EquiangularSeventh.GramBridge.perron_deg_le_31`, `EquiangularSeventh.GramBridge.F_pos`, `EquiangularSeventh.GramBridge.no_deg32`, `EquiangularSeventh.GramBridge.deg_le_nine`, `EquiangularSeventh.GramBridge.perron_deg_le_nine` |
| `lem:low` | `EquiangularSeventh.Unconnected.abs_eig`, `EquiangularSeventh.Unconnected.zero_reach`, `EquiangularSeventh.Unconnected.zero_low`, `EquiangularSeventh.Unconnected.finrank_le_quarter`, `EquiangularSeventh.Unconnected.kerQ_caseII` |
| `lem:support` | `EquiangularSeventh.KClass.NS`, `EquiangularSeventh.KClass.eig_zero`, `EquiangularSeventh.KClass.finrank_le_NS`, `EquiangularSeventh.KClass.notk_branch` |
| `lem:cubic` | `EquiangularSeventh.CubicBound.eig3`, `EquiangularSeventh.CubicBound.finrank_le`, `EquiangularSeventh.CubicBound.cubicQ`, `EquiangularSeventh.CubicBound.finrank_le_cubic`, `EquiangularSeventh.CubicBound.graph_bound`, `EquiangularSeventh.CubicBound.norm_le_of_ball`, `EquiangularSeventh.CubicBound.graph_bound_ball`, `EquiangularSeventh.KClass.cube_diag`, `EquiangularSeventh.KClass.m_le_deg` |
| `lem:tests` | `EquiangularSeventh.BallTests.push`, `EquiangularSeventh.BallTests.push_dot`, `EquiangularSeventh.BallTests.push_quad`, `EquiangularSeventh.BallTests.half_diff`, `EquiangularSeventh.BallTests.edge_gap`, `EquiangularSeventh.BallTests.vertex_test`, `EquiangularSeventh.BallTests.vertex_test_strict`, `EquiangularSeventh.BallTests.edge_test`, `EquiangularSeventh.BallTests.edge_test_strict`, `EquiangularSeventh.BallTests.star_test`, `EquiangularSeventh.BallTests.star_test_strict`, `EquiangularSeventh.BallTests.vertex_test_plus`, `EquiangularSeventh.BallTests.edge_test_plus`, `EquiangularSeventh.BallTests.star_test_plus`, `EquiangularSeventh.BallTests.dstar_test_plus` |
| `lem:discharge` | `EquiangularSeventh.Discharging.lemmaA`, `EquiangularSeventh.Discharging.lemmaA0`, `EquiangularSeventh.Discharging.lemmaA_edges`, `EquiangularSeventh.KClass.GS`, `EquiangularSeventh.KClass.GS_vtx`, `EquiangularSeventh.KClass.GS_edge`, `EquiangularSeventh.KClass.GS_le7`, `EquiangularSeventh.KClass.peel`, `EquiangularSeventh.KClass.peel_univ` |
| `lem:stages` | `EquiangularSeventh.KClass.KHyp`, `EquiangularSeventh.KClass.ExitHyp`, `EquiangularSeventh.KClass.stage_m1'`, `EquiangularSeventh.KClass.stage_0'`, `EquiangularSeventh.KClass.stage_1'`, `EquiangularSeventh.KClass.stage_2'`, `EquiangularSeventh.KClass.card_NS_le`, `EquiangularSeventh.KClass.card_B3`, `EquiangularSeventh.KClass.B3_le_265`, `EquiangularSeventh.KClass.B3_le_121` |
| `prop:branch` | `EquiangularSeventh.KClass.k_branch'`, `EquiangularSeventh.KClass.k_branch`, `EquiangularSeventh.KClass.rung_triangle_free`, `EquiangularSeventh.KClass.TriFree` |
| `prop:noconn` | `EquiangularSeventh.Unconnected.Closed`, `EquiangularSeventh.Unconnected.exists_min`, `EquiangularSeventh.Unconnected.G0`, `EquiangularSeventh.Unconnected.G0_deg_le`, `EquiangularSeventh.Unconnected.G0_trifree`, `EquiangularSeventh.Unconnected.khyp_G0`, `EquiangularSeventh.Unconnected.big_of_khyp`, `EquiangularSeventh.Unconnected.exit_G0`, `EquiangularSeventh.Unconnected.eig_le_G0`, `EquiangularSeventh.Unconnected.kerQ_noconn` |
| Bridges between the definitions of `Statement` and those of the proof modules | `EquiangularSeventh.isCode_iff`, `EquiangularSeventh.negGraph_eq`, `EquiangularSeventh.perronCode_iff`, `EquiangularSeventh.triFree_iff_cliqueFree` |
| Lines form: every code of `n ≥ 1129` vectors has a Perron switching; in every Perron switching `Δ ≤ 9`, and a triangle-free graph gives `3n + 4 ≤ 4d` | `EquiangularSeventh.Unconnected.lines_rung_tf` |

## Cited from the literature

Not checked in Lean; each item is quoted or cited in the note.

- The question: Conjecture 5.1 of Ge and Liu (arXiv:2606.29392v1), the case of odd `1/α` of
  Balla's Conjecture 1.7 (arXiv:2110.15842v5), with Balla's sentence on odd `1/α`.
- The correspondence between sets of `n` equiangular lines with angle `arccos α` in `ℝ^d` and
  spherical `{±α}`-codes of size `n` in `ℝ^d` (Ge and Liu, Lemma 3).
- `N_α(d) ≤ max(binom(1/α² - 1, 2), 2d)` (Balla, Theorem 1.2); the cases `α = 1/3, 1/5,
  1/(1+2√2)` of Conjecture 1.7 (cited, not read; as stated by Ge and Liu, Section 1), and its
  failure for infinitely many `α` (Ge and Liu, Theorem 3).
The next questions are the formulas of the section "Further questions" of the note.

## Reading of the source

- Attributions of proof steps (the remarks headed "sources"): the note's comparison of its lemmas with equation (4),
  Lemmas 3, 6, 7, 8, 9, inequality (6), Theorem 5 and the proof of Theorem 2 of Ge and Liu, and with Theorem 2.1 and
  Lemmas 3.1, 3.2, 3.6 and Section 3 of Balla (both papers read). The Lean proofs are self-contained; the note names the
  step each source contains.
