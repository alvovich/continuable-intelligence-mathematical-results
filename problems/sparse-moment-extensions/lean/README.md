# Sparse homogeneous moment extensions

This Lean project accompanies [the mathematical note](../sparse-moment-extensions.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `SparseMomentExtension.lean`.

## Formal scope

The declarations are in the `SparseMomentExtension` namespace.

| Note | Lean declarations |
| --- | --- |
| Restriction duality and equality of closures | `restriction_closure_dual`, `equal_restriction_closures` |
| Robinson nonnegativity and zero cases | `robinson_sorted`, `robinson_nonneg`, `robinson_zero` |
| Failure of positive representability | `testingForm_zero`, `exposing_integral`, `testing_integral`, `no_sparse_measure` |
| Prefix and tail atoms in the algebraic locus | `joined_mem_closure`, `tailOnly_mem_closure`, `closure_subset_algebraicPrefix` |
| Octic moment matrix and Gram pairing | `certificate_entry`, `pivot_positive`, `functional_gram`, `exact_sparse_gap` |
| Sextic boundary limit and zero-row contradiction | `sexticPrefix_scaling`, `sextic_boundary_limit`, `sextic_boundary_no_moment_completion` |
| Sparse moment cone from sphere evaluations and from positive measures | `isClosed_hull_of_compact_normalized`, `formEvaluation_mem_sphere_cone`, `integral_mem_finite_positive_conic_hull`, `sparse_positiveMeasures_subset_momentImage`, `sparse_homogeneous_moment_extension_exact` |
| The face lattice is a direct summand | `active_lexBlock_difference_tied`, `active_lexBlock_zero_surplus_edge`, `edgeLattice_eq_componentSum_kernel`, `rowSynthesis_split_of_unitTriangular`, `exposed_difference_lattice_split` |
| Real projective limits and density in the prefix variety | `support_closed_under_binomial`, `nonzero_parameters_of_binomial_and_split`, `mem_closure_projectiveGenerators_of_face_parameters`, `lex_realProjectiveCone_eq_closure` |
| Section identity on the retained span | `gram_section_eq_of_projective_density`, `lex_exact_projective_section`, `restriction_duals_of_exact_section` |
| Equality of the images under no common zero | `lex_sparse_restriction_eq_of_no_common_zero` |
| Under no common zero: positive minimum δ of the retained square sum h on the sphere, the mass bound L(h)/δ for representing masses on the sphere, and closedness of the sparse moment cone | `retainedSquareSum_mem_span`, `retainedSquareSum_pos`, `retainedSquareSum_min_pos`, `exists_retainedSquareSum_coords`, `sparse_mass_le`, `sparseMoment_exists_sphere_atoms`, `isClosed_sparseMomentImage_of_no_common_zero` |

The general theorem is `sparse_homogeneous_moment_extension_exact`.
It establishes the positive-measure characterization, inclusion and
equality of closures at every lexicographic cutoff, and equality when
the retained monomials have no common unit-sphere zero. The literal
complex-projective density and section identity are proved within the
project. The declarations `ternary_octic_level_seven_exact` and
`ternary_sextic_level_four_exact` prove the rational strict gap and
the two nonclosedness claims using those same restriction cones.

## Outside the Lean project

### Cited from the literature
- The Richter–Tchakaloff theorem, in the form of di Dio and Schmüdgen, gives a finite atomic measure on the retained function space (Section 1.1, first paragraph).
- The mass-bound argument is the standard positive-test criterion for truncated moment cones of Nie (Section 1.1, last paragraph).

### Reading of the source
- Open Problem 4 of Goel, Hess and Kuhlmann asks how the duals of their intermediate cones relate to sparse homogeneous moments; the cones C_i, the prefix varieties V_i and the restriction images M_i and E_i are read from their Section 3.2 (Section 1, first paragraph, and Section 1.1).
- The section identity is equation (7) in Goel, Hess and Kuhlmann, Open Problems, and Theorem 3.1 in Goel, Hess and Kuhlmann, A Refinement of Hilbert's 1888 Theorem (Section 1.1, last paragraph).
- The form F(x, y, z) = R(x², y², z²) is the Robinson sextic of Robinson and of Choi, Lam and Reznick (Section 1.3, paragraph "No representing measure").
