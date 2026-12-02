# Positive reduction with a prescribed unobservable kernel

This Lean project accompanies [the mathematical note](../prescribed-unobservable-kernel.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `PositiveObservableReduction.lean`.

## Formal scope

All declarations below are in the namespace `PositiveObservableReduction`.

| Result | Declarations |
|---|---|
| Prescribed-kernel split, simplicial column cone, nonnegative idempotent and feasibility | `exact_criterion`, `finite_test`, `nonnegative_idempotent_factor` |
| Finite observability kernel, output identities and positivity | `mem_observability_ker_all`, `reduced_intertwining`, `reduced_output`, `reduced_nonnegative` |
| Proper reachable step and weighted observable complement | `five_state_reachable`, `five_state_coordinate_identities`, `five_state_reduction`, `coordinate_projector`, `metric_pos_def`, `weighted_observable_complement` |
| Obstruction and alternative realization | `exampleC_rank`, `example_projector_identity`, `no_four_to_three_factors`, `no_five_to_three_factors`, `alternative_three_state_realization` |
| Proof of Theorem 1: the implications through the column cone and the inclusion-minimal generating columns of a nonnegative idempotent | `split_implies_simplicial`, `simplicial_implies_split`, `split_implies_projector`, `projector_iff_feasible`, `exists_minimal_columns`, `unique_column_coefficients`, `projector_implies_split`, `rank_eq_of_split` |
| Section 2: invariance of the observability kernel and the rank lower bound for linear encodings | `observability_ker_invariant`, `observability_rank_le_of_all_time_decoder` |
| Proposition 2: the kernel of `C` and the minimal dimension three for the zeroth Markov parameter | `example_kernel`, `example_realization_dim_lower` |
| Section 2, last sentence: exact quotient identities for nonnegative replacements whose transition preserves `N` and whose output annihilates `N` | `replacement_intertwining`, `replacement_output` |
| Proof of Proposition 2: the weighted complement is `im(Q⁻¹ Oᵀ)` for the reachable system's observability matrix, with `Q⁻¹` positive definite | `exampleQinv`, `metricS_mul_metricL`, `exampleQ_mul_Qinv`, `exampleQ_inv`, `exampleQinv_pos_def`, `observability_zero_transpose_mulVec`, `exampleC_mul_metricS`, `exampleQinv_mul_C_transpose_mulVec`, `weighted_complement_eq_range_inverse` |
| Last paragraph before the Lean paragraph: duality with the reachable criterion, the reachable space `im Oᵀ` of the transposed system and the nonnegative retraction onto it | `reachableSpace`, `transpose_observability_mulVec`, `transpose_power_mem_range`, `reachableSpace_transpose`, `mem_ker_iff_orthogonal_range_transpose`, `ker_eq_of_range_transpose_eq`, `exists_left_inverse`, `range_transpose_eq_of_split`, `nonnegative_transpose`, `positiveSplit_iff_retraction` |

The algebraic criterion is generic over linearly ordered fields, including
the real and rational fields.

The theorem `observability_rank_le_of_all_time_decoder` checks the lower bound
for every linear encoding from which all initial-state outputs can be decoded.
The theorem `example_realization_dim_lower` checks that matching the zeroth
Markov parameter of the five-state example already needs three states.

The reachable space `reachableSpace A B` is the span of all vectors `A^k B u`.
In `positiveSplit_iff_retraction` the retraction `J_d E_d` onto `im Oᵀ` has
inner dimension `rank O`, and the split is `E = J_dᵀ`, `J = E_dᵀ`.

## Outside the Lean project

### Cited from the literature
- Rational linear feasibility admits a polynomial-time decision algorithm, Khachiyan (Section 1, paragraph after Theorem 1).

### Reading of the source
- Proposition 3 of the fourth arXiv version of Cortese, Grigoletto, Ticozzi and Ferrante gives a condition involving an observable complement; its Q-orthogonal projector has kernel ker O, and Section II-C allows other projectors with that image (Section 3, first paragraph).
- The projector–cone equivalence of Theorem 1 is the finite orthant case of Mupasiri and Prophet, Theorem 1, by transposing the projector; the factorization of nonnegative idempotents is classical (Flor), and the same column-cone geometry is used in separable nonnegative factorization (Kumar et al., Bittorf et al.) (last paragraph before the Lean paragraph).

### Scope
- Specifying the kernel in the observable reduction gives the direct linear test of Theorem 1 (last paragraph before the Lean paragraph).

### Argued in the note
- For rational O, a rational kernel basis spans the real kernel, and the linear system of condition (4) has a rational solution whenever it has a real one, so the same test decides feasibility over either field (Section 1, paragraph after Theorem 1).
- The test is a rational linear feasibility problem in n^2 variables with polynomially many constraints; rational elimination has polynomial bit complexity, and for rational system data the bit lengths of all C A^k, k < n, are polynomial in the input bit length; this gives a polynomial-time decision test for the prescribed-kernel problem (Section 1, paragraph after Theorem 1).
- If (A, B) is reachable, the reduced system is reachable and observable, so r is its minimal linear realization dimension (Section 2).
