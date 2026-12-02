# Positive reachable reduction for Metzler generators

This Lean project accompanies [the mathematical note](../metzler-reachable-reduction.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `MetzlerReachableReduction.lean`.

## Formal scope

All declarations below are in the namespace `MetzlerReachableReduction`.

- `Reachability` verifies `reachable_scalar_shift`,
  `state_restriction`, `exact_state_and_output` and
  `exact_reachable_reduction` for real matrices on arbitrary finite index
  types. The output identity uses mathlib's actual matrix exponential.
- `Positivity` verifies `retraction_of_rows`, the construction from a
  supplied row selection meeting the stated test. It verifies the exact
  nominal result in `positive_reachable_reduction` and the sign result in
  `perturbed_signs` for every Metzler generator and nonnegative input and
  output matrix, with the maps fixed.
- `Example` verifies the nominal reachable retraction and compressed triple,
  the Metzler signs, the complex spectrum condition for Hurwitz stability,
  and arbitrarily small perturbations. It calculates the impulse response
  and actual complex resolvent transfer, proves that the cleared numerator
  is nonzero at the double pole, and rules out every real one-state impulse
  model. See `nominal_retraction`, `example_compressed_triple`,
  `generator_metzler`, `generator_hurwitz`, `generator_arbitrarily_close`,
  `impulse_formula`, `transfer_formula`, `transfer_cleared_numerator`,
  `double_pole_numerator_nonzero` and `no_scalar_impulse`.

- `ExactCriterion` verifies both directions of the row-selection
  criterion (`positive_reachable_reduction_criterion`), including the
  construction of a row selection from a nonnegative retraction. It
  also verifies the initial-state and forced responses, reduced
  reachability, Hurwitz stability under exact restriction, the
  zero-dimensional obstruction, and exactness for perturbations that
  preserve the reachable space and input range.

## Correspondence with the note

| Note | Lean declarations |
| --- | --- |
| Theorem 1, the row-selection criterion in both directions | `positive_reachable_reduction_criterion`, `retraction_of_rows`, `rows_of_retraction`, `positive_diagonal_rows_of_retraction`, `row_test_iff_nonnegative_retraction` |
| Theorem 1, scalar shift, exact identities (2) and signs | `reachable_scalar_shift`, `exists_nonnegative_shift`, `state_restriction`, `exact_state_and_output`, `exact_reachable_reduction`, `positive_reachable_reduction`, `metzler_compress`, `perturbed_signs`, `exp_nonnegative_of_metzler` |
| Section 2, responses, reduced reachability, Hurwitz stability, q = n and q = 0 | `exact_initial_response`, `exact_forced_response`, `compressed_reachable_eq_top`, `compressed_hurwitz`, `full_dimension_retraction`, `input_eq_zero_of_reachable_eq_bot` |
| Section 2, exactness for perturbations preserving R and the input range | `exact_perturbed_reduction` |
| Section 2, the example | `nominal_retraction`, `example_compressed_triple`, `generator_metzler`, `generator_hurwitz`, `generator_arbitrarily_close`, `impulse_formula`, `transfer_formula`, `transfer_cleared_numerator`, `double_pole_numerator_nonzero`, `no_scalar_impulse` |

## Outside the Lean project

### Reading of the source
- Section V of the fourth arXiv version of Cortese, Grigoletto, Ticozzi and Ferrante lists extension of the reachable reduction to general Metzler generators as future work; the row-selection criterion is their Theorem 3 (Section 1, first paragraph; Theorem 1).
- The scalar shift for Metzler matrices is standard, as in Grussler and Rantzer, Corollary 2 (proof of Theorem 1).

### Scope
- The conditions A′R ⊆ R and im B′ ⊆ R are sufficient conditions for a common state restriction; positivity of the compressed triple holds throughout the sign class, including when perturbation destroys exactness (Section 2, second paragraph).
