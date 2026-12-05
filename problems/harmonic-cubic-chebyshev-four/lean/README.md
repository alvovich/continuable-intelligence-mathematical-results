# The smallest Chebyshev ratios of harmonic cubic forms in dimensions three and four

This Lean project accompanies the note "The smallest Chebyshev ratios of harmonic cubic forms in dimensions three and
four" by SOTA PROJECT. The question is Conjecture 6.8 of V. Tkachev, arXiv:2610.13532v1.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicCubicFour.lean`. The main theorem is `HarmonicCubicFour.main`, of type
`HarmonicCubicFour.Statement`; the definitions and the statement are in `HarmonicCubicFour/Statement.lean`.

## Formal scope

A harmonic cubic form is a polynomial `p : MvPolynomial (Fin n) ℝ`, homogeneous of degree three with zero Laplacian.
`supNorm p` is the supremum of `|p|` on the unit sphere of `EuclideanSpace ℝ (Fin n)`, `meanSq p` the average of `p²` with
respect to the surface measure, `ratio p` the quotient of `supNorm p ^ 2` by `meanSq p`. `IsSmallestRatio n κ q` says that
`κ` is the least ratio of a nonzero harmonic cubic form on `ℝⁿ` and that it is attained exactly by the forms `c * q (A x)`
with `c ≠ 0` and a linear isometry `A`. `Statement` is the conjunction of `IsSmallestRatio 3 (35/9) (X 0 * X 1 * X 2)` and
`IsSmallestRatio 4 (32/9) lawson`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicCubicFour.main`, `HarmonicCubicFour.three`, `HarmonicCubicFour.four` |
| `lem:change` | `HarmonicCubicFour.isHarmonicCubic_change`, `HarmonicCubicFour.val_change`, `HarmonicCubicFour.ratio_of_val`, `HarmonicCubicFour.ratio_of_val4` |
| `lem:normal` | `HarmonicCubicFour.normal_form`, `HarmonicCubicFour.value_on_meridian`, `HarmonicCubicFour.exists_normal`, `HarmonicCubicFour.exists_cubic`, `HarmonicCubicFour.laplacian_cubic`, `HarmonicCubicFour.crit` |
| `lem:mean` | `HarmonicCubicFour.meanSq_normal`, `HarmonicCubicFour.meanSq_prodForm`, `HarmonicCubicFour.supNorm_prodForm`, `HarmonicCubicFour.polar`, `HarmonicCubicFour.mean_eq`, `HarmonicCubicFour.mom_two`, `HarmonicCubicFour.mom_four`, `HarmonicCubicFour.mom_six`, `HarmonicCubicFour.mom_odd` |
| `lem:meridian` | `HarmonicCubicFour.meridian` |
| `lem:extremal` | `HarmonicCubicFour.extremal` |
| `lem:three` | `HarmonicCubicFour.exists_cos_ge` |
| `lem:product` | `HarmonicCubicFour.exists_product` |
| `lem:mean4` | `HarmonicCubicFour.meanSq_quart`, `HarmonicCubicFour.hasG_quart`, `HarmonicCubicFour.hasG_norm4`, `HarmonicCubicFour.supNorm_lawson`, `HarmonicCubicFour.lawson_facts` |
| `lem:fork` | `HarmonicCubicFour.exists_pole`, `HarmonicCubicFour.meridian_upper`, `HarmonicCubicFour.crit4`, `HarmonicCubicFour.exists_diag`, `HarmonicCubicFour.relations`, `HarmonicCubicFour.fork`, `HarmonicCubicFour.msq3_le` |
| `lem:capture` | `HarmonicCubicFour.exists_frame`, `HarmonicCubicFour.capture`, `HarmonicCubicFour.capture_ge` |
| `lem:normal4` | `HarmonicCubicFour.exists_model`, `HarmonicCubicFour.exists_max`, `HarmonicCubicFour.MaxAt.normal`, `HarmonicCubicFour.msq_cubCoef`, `HarmonicCubicFour.ovp_le_one` |
| `lem:rows` | `HarmonicCubicFour.Model.rowT`, `HarmonicCubicFour.Model.rowS`, `HarmonicCubicFour.Model.rowSt`, `HarmonicCubicFour.Model.rowR`, `HarmonicCubicFour.rowC`, `HarmonicCubicFour.ov_swap`, `HarmonicCubicFour.ov_refl`, `HarmonicCubicFour.Model.turn`, `HarmonicCubicFour.Model.conj` |
| `lem:products` | `HarmonicCubicFour.average_nonneg`, `HarmonicCubicFour.mean_four`, `HarmonicCubicFour.mean_five`, `HarmonicCubicFour.mean_six`, `HarmonicCubicFour.avg_four`, `HarmonicCubicFour.avg_five`, `HarmonicCubicFour.avg_six` |
| `lem:cells` | `HarmonicCubicFour.cell_a`, `HarmonicCubicFour.cell_b`, `HarmonicCubicFour.cell_c`, `HarmonicCubicFour.cell_d`, `HarmonicCubicFour.cell_e`, `HarmonicCubicFour.cell_f`, `HarmonicCubicFour.cell_g`, `HarmonicCubicFour.cell_h` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, the sup norm of a normal form | `HarmonicCubicFour.supNorm_normal` |
| Section 4, the case of equality | `HarmonicCubicFour.certificate`, `HarmonicCubicFour.exists_turn`, `HarmonicCubicFour.cub_lawson` |
| Sections 3 and 4, the scaling to the sup norm one | `HarmonicCubicFour.exists_unit`, `HarmonicCubicFour.meanSq_pos` |

In the files `CellA.lean` to `CellH.lean` the list of rows and products is data; the tactic `linarith` finds the multipliers
and the kernel checks the resulting identity.

## Outside the Lean project

### Cited from the literature
* From Tkachev's paper: `κ₅ = 3`, attained by Cartan's cubic (Theorem 4.1), the strict local minimality of
  `x₁x₂x₃` and of the Lawson cubic modulo rotations and scaling (Theorem E), `κ₃ ≥ 5/2` (Proposition 6.5,
  from Agrachev, Kozhasov and Uschmajew, whose paper is cited, not read), and the representing measure of the Lawson cubic
  (Proposition 9.13) (remark "Literature" in Section 1).
* Octupolar potentials: the normal form at a maximum and the boundary equation of the forms whose global
  maximum is the pole, in Sections 2 and 4 of Chen, Qi and Virga (arXiv:1701.06761), after Gaeta and Virga
  (cited, not read; as cited by Chen, Qi and Virga) (same remark).

### Reading of the source
* That the orbit in the theorem is that of `O(4)`, and that the circle of the points `P_j` of Section 3 is
  the idempotent circle (2.9) of Tkachev's paper (same remark).
* The record of the search: no proof of either equality was found (same remark).

### Scope
* The second question of Problem 11.2 of the source (attainment of `κ_n` by a Hsiang cubic for every `n`)
  is the next question, and the question of Remark 6.6 of the source is a further question.

### Argued in the note
* Tkachev's form `u = v₀v₂v₃ + (v₂² - v₃²) v₁ / 2` of the Lawson cubic satisfies `ℓ = 2u` under
  `(x₁, x₂, x₃, x₄) = (v₂, v₃, v₁, -v₀)` (remark "Literature" in Section 1).
