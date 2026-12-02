# Location of a Chebyshev center for an oblique projection

This Lean project accompanies [the mathematical note](../chebyshev-center-location.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `CenterLocation.lean`; it imports `CenterLocation/Basic.lean` and `CenterLocation/Prior.lean`.

## Formal scope

| Declaration in CenterLocation | Mathematical statement |
| --- | --- |
| modelProjection_idempotent, modelProjection_not_selfAdjoint, observation_coisometry | The specified model projection is idempotent and oblique, and the observation has orthonormal rows. |
| proposed_plane | The proposed center subspace is the plane where the second coordinate is zero. |
| strict_feasibility, compact_fiber, exists_center | Every datum within distance 1/100 of the reference datum has a strictly feasible point, a compact feasible set, and a Chebyshev center. |
| first_coordinate_at_datum, second_coordinate_lower | The first coordinate is at least 3/4 at the reference datum. The second coordinate is greater than 1/16 throughout the datum neighborhood. |
| squared_distance_improves, squared_worstDistance_improves | The upward shift by 1/16 decreases every squared distance and the squared worst distance by more than 1/256. |
| center_outside_proposed_plane, counterexample | Every center lies outside the proposed plane, throughout the datum neighborhood and in particular at the reference datum. |
| fixes_orthogonal_of_prior_bound, adjoint_eq_of_priors_eq, prior_ne_distancePrior | In a real Hilbert space, if a projection P is oblique (P* ≠ P), then for every ε > 0 the prior ‖Pf‖ ≤ ε differs from dist(f, ker P) ≤ ε: equality of the two priors for one ε > 0 forces P to fix (ker P)^⊥ pointwise and hence to be self-adjoint. |
| modelPrior_ne_distancePrior | For the model projection, the point ε e₁ is at distance at most ε from V = ker P while ‖P(ε e₁)‖ = √2 ε, so the two priors differ for every ε > 0. |

## Outside the Lean project

### Reading of the source

- Foucart and Liao, Section 5, Question 1, ask whether a local Chebyshev center lies in V + ran Λ* when the assumptions on the model projection and observation map are relaxed; the note takes V = ker P and retains the prior ‖Pf‖ ≤ ε of their equation (25) (first paragraph).
- The reflection argument for the orthogonal case is the one recorded in the TruReTuring discussion of Question 1 (paragraph 'Orthogonal case').

### Argued in the note

- When P is the orthogonal projection onto V^⊥, for every bounded observation Λ : H → R^m the subspace S = V + ran Λ* is closed with S^⊥ = V^⊥ ∩ ker Λ, reflection across S preserves both constraints, the Chebyshev center of a nonempty bounded feasible set in a Hilbert space is unique by the parallelogram identity, and hence it lies in S (paragraph 'Orthogonal case').
