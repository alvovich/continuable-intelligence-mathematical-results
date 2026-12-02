# Nonconvergence of passive projection products

This Lean project accompanies [the mathematical note](../passive-projection-products.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `PassiveProjectionProducts.lean`.

## Formal scope

PassiveProjectionProducts verifies the concrete angle, norm-continuous
passive orthogonal projections, and the exact reverse right-endpoint
product. The primary declarations are continuous_angle, projection_rank,
projection_orthogonal, projection_passive, monitoring_apply_unitVector,
exists_cosine_reciprocal_bound, monitoring_near_both, and no_strong_limit.
The formal limit theorem uses the full directed set of finite
partitions on the fixed interval [0,1].

## Note and Lean

All declarations are in the namespace `PassiveProjectionProducts`; names
written `Partition.…` are in `PassiveProjectionProducts.Partition`.

In the module `Compression`, `P` is `rankOne ℂ u u` for a unit vector `u` in a complex inner
product space and `U` is a contraction. `compressed_not_tendsto` takes the nonconvergence of
`(U(1/n) P)^n u` cited from Matolcsi and Shvidkoy and the convergence `U(1/n) u → u` as
hypotheses, and `V`, `W` stand for `U(-1)` and its inverse `U(1)`. `rightProduct P p` is the
reverse right-endpoint product `P_{t_m} ⋯ P_{t_1}` of an arbitrary family over a partition.

| Note | Lean declarations |
| --- | --- |
| Theorem, the angle and its continuity at 0 | `angle`, `abs_angle_le`, `continuous_angle` |
| Theorem, norm-continuous rank-one orthogonal projections, passive for the identity evolution | `continuous_projection`, `projection_rank`, `projection_orthogonal`, `projection_passive` |
| Theorem, the cosine formula for the product applied to the initial unit vector | `monitoring_apply_unitVector` |
| Proof, refinements with energy at most 2^(-n) times the base energy, the bound on the distance of the cosine product to 1, and refinements with product near the terminal vector | `Partition.exists_angle_midpoint`, `Partition.exists_edge_small_energy`, `Partition.exists_refinement_small_energy`, `Partition.abs_cosine_le_one`, `Partition.abs_cosine_sub_one_le`, `Partition.exists_cosine_near_one` |
| Proof, the reciprocal block, its energy at least n/2, the exponential bound and refinements with product near 0 | `angle_reciprocal`, `squared_increment_ge`, `block_energy`, `square_block_energy`, `abs_angle_le_quarter`, `Partition.abs_cosine_le_exp`, `exists_cosine_reciprocal_bound`, `exists_cosine_near_zero` |
| Theorem, both cluster values above every base partition and no strong limit along the refinement net | `monitoring_near_both`, `no_limit_on_initial_vector`, `no_strong_limit` |
| Scope paragraph, P_1 P_0 is not P_0 | `measurement_condition_fails` |
| Paragraph "Earlier infinite-dimensional counterexample": compressing `(U P)^n u` to `(P U P)^n u` changes it by at most `‖(U - I) u‖`, so the compressed sequence also fails to converge | `norm_sub_inner_smul_le`, `norm_pow_sub_compressed_le`, `compressed_not_tendsto` |
| Scope paragraph: with `PQ = Q` for every pair and `U = I`, the products collapse to the first factor applied to the input | `rightProduct`, `rightProduct_point`, `rightProduct_step`, `monitoring_eq_rightProduct`, `rightProduct_mul_absorb`, `rightProduct_collapse`, `rightProduct_collapse_apply` |

## Outside the Lean project

### Cited from the literature
- Matolcsi and Shvidkoy give a unitary group U on L^2[0,1] and a fixed rank-one orthogonal projection P for which (U(1/n)P)^n u fails to converge for a unit vector u in the range of P (paragraph "Earlier infinite-dimensional counterexample").
- Schied's dyadic example, Proposition 2.7 of his paper: the dyadic squared-increment sums of his sum of two functions (paragraph "Scope").
- Davis, Obłój and Siorpaes, Theorem 7.1: prescribed finite quadratic variation for paths with infinite 2-variation on every subinterval (paragraph "Scope").

### Reading of the source
- The product of Dahya's equation (7.36) for the identity evolution is the reverse right-endpoint product M_Π = P_{t_m} ⋯ P_{t_1} (Section 1, first paragraph).
- Problem 7.5 of Dahya asks for the strong limit of these products (Theorem).
- The subdivision in angle values goes back to Freedman, in the proof of Theorem 7.1 of Davis, Obłój and Siorpaes (proof of the Theorem).
- Dahya's measurements additionally satisfy PQ = Q for every pair of members of the family, Definition 7.7 and the preceding paragraph (paragraph "Scope").

### Scope
- The angle of the Theorem is smooth for t > 0, and its oscillations at the initial endpoint give the direct quantitative bound e^(-n/π^2) (paragraph "Scope", last sentence).

### Argued in the note
- The directed set of all finite partitions of [0,1] is a self-similar partition system in the sense of Dahya, Definition 7.1: splitting at α in (0,1) and normalizing the two subintervals gives the affine decomposition; for α = 0 or 1 the original partition is used (Section 1, first paragraph).
- For the Matolcsi–Shvidkoy group and projection, the moving frame Q_t = U(-t)PU(t) is a norm-continuous path, passive for the identity evolution, and its right-endpoint product on the equal grid, applied to u, is U(-1)(PU(1/n)P)^n u (paragraph "Earlier infinite-dimensional counterexample").
- Inserting a point w before the right endpoint v of a cell changes the product by at most ‖Q_w − Q_v‖; adjoining a fixed base partition to an equal grid changes the product by a quantity tending to zero; hence the moving-frame products have no strong limit along the full refinement net (paragraph "Earlier infinite-dimensional counterexample").
- With half of Schied's sum of two functions as the angle, the dyadic cosine products tend to e^(-1/6) and e^(-1/3) along the two parities, by log cos d = −d^2/2 + O(d^4), and the insertion estimate preserves both limits over every base partition (paragraph "Scope").
- Prescribing terminal quadratic variation A in the construction of Davis, Obłój and Siorpaes yields the cluster value e^(-A/2) u_1 by the cosine formula, and varying A gives both extremes 0 and u_1 (paragraph "Scope").
