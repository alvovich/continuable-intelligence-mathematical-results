# Closure of exact atomic masses

This Lean project accompanies [the mathematical note](../exact-mass-closure.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `ExactAtomicMasses.lean`.

## Closure of exact atomic masses

`ExactAtomicMasses.linear_measured_moment_fiber_closure` proves both
fiber formulas for the actual positive matrix measures and the given
linear functional on the finite-dimensional test space. The project
also proves exact marked cubature and the zero-normalization,
substitution and isolated-site conclusions.

`ExactAtomicMasses.measuredInterval_iff` and `measuredInterval_two_atoms`
prove the calculation for arbitrary positive Borel measures and
attainment by at most two atoms. The closure, omitted masses and
downward closure are all verified. The compact continuous scalar
theorem and the positive measurable scalar counterexample are checked
in the same project.

## Correspondence with the note

The declarations below are in the `ExactAtomicMasses` namespace.

| Note | Lean declarations |
| --- | --- |
| Theorem 1, feasibility, two atoms, closure, missing masses and downward closure | `measuredInterval_iff`, `measuredInterval_two_atoms`, `measuredInterval_closure`, `measuredInterval_missing`, `measuredInterval_downward`, `exactMass_iff`, `closure_exactMass`, `missing_masses`, `not_isClosed_exactMass`, `downward_exactMass_eq_closure` |
| Section 1.2, zero normalization for c = 0 | `linear_measure_nonneg_and_zero_normalization`, `matrix_measure_nonneg_and_zero_normalization` |
| Proof of Theorem 2, exact marked cubature and the first fiber formula | `exists_exact_marked_cubature`, `scaled_exactMass_mem_convexHull`, `measuredMass_iff_liftedAtoms` |
| Proof of Theorem 2, minimal face, compact hull and the closure identity for fibers | `faceAt_minimal`, `mem_intrinsicInterior_faceAt`, `isClosed_faceAt`, `CompactMixtures.compact_convexHull`, `closure_fiber_eq`, `closure_fiber_of_relative_ball`, `closure_hull_eq_hull_closure`, `minimalFace_fiber_closure` |
| Theorem 2, both fiber formulas and the closedness criteria | `linear_measured_moment_fiber_closure`, `exact_measured_moment_fiber_closure`, `isClosed_offpoint_fiber_of_substitution`, `normalized_measuredMass_isClosed_of_substitution`, `measuredMass_isClosed_of_isolated`, `linear_measuredMass_isClosed_of_isolated` |
| Corollary 3, compact continuous scalar closedness | `linear_scalar_measuredMass_isClosed`, `scalar_measuredMass_isClosed`, `compact_scalar_moment_fiber_isClosed`, `closed_scalar_fiber_of_single_added_zero` |
| Corollary 3, the measurable counterexample and positive representation of its affine tests | `scalarExampleMass_iff`, `scalarExampleMass_not_closed`, `scalarDomain_affine_positive_representation` |

## Outside the Lean project

### Cited from the literature
- Exact-mass cubature, Mädler and Schmüdgen I, Lemma 7.2 (proof of Theorem 2); `exists_exact_marked_cubature` proves the step used.
- Compactness of the downward closure, Mädler and Schmüdgen II, Proposition 6.5, used for attainment of the scalar maximum mass (proof of Corollary 3); the Lean proof of the corollary does not depend on it.

### Reading of the source
- Question 6.14 of Mädler and Schmüdgen II asks when the exact mass set is closed (Section 1, first paragraph).
- The Löwner downward closure of Theorem 1 is the object whose compactness is proved in Mädler and Schmüdgen II, Proposition 6.5 (proof of Theorem 1).
- The closure identity for fibers follows from the relative-interior intersection and projection rules of Rockafellar, Corollary 6.5.1 and Theorem 6.6, and of Bertsekas, Propositions 1.3.6 and 1.3.8; the note also gives a direct correction proof (proof of Theorem 2).
- The scalar application uses the minimal-face description of possible atoms and maximal mass attainment of di Dio and Schmüdgen, Proposition 29 and Section 10 (paragraph before Corollary 3).
- The measurable example satisfies condition (PC) of Mädler and Schmüdgen II (proof of Corollary 3).
