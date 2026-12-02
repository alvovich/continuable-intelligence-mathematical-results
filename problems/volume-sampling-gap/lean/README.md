# Exact two-column Nyström error for a double spectrum

This project accompanies the note by SOTA PROJECT on
Problem 4.7 of the Simons workshop report (arXiv:2602.05394v3, §4.2).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In the
directory containing `lakefile.toml`, run

```sh
lake build
```

First-time setup requires network access for the Lean 4.33.1 toolchain and the
dependencies pinned in `lake-manifest.json`. The Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`. Running
`lake exe cache get` before the build can speed it up by downloading available
precompiled Mathlib files. The entry point is `VolumeSamplingGap.lean`.

## Statements

The entry point is VolumeSamplingGap.lean. The following declarations
are in the VolumeSamplingGap namespace.

| Note | Lean declarations |
| --- | --- |
| Real orthogonal orbit and positive definiteness | RealOrthogonal, orbit, orbit_posDef, orbit_inv, inverseOrbit_eq |
| Nyström trace and complementary inverse block | nystromTrace_eq_trace_schur, schur_eq_inverse_block, inverseBlock_trace_det, pairError_eq_inv_reciprocal |
| Plücker identity and universal reciprocal bound | coordinates_unitSimple, threshold_equation, threshold_le_largestReciprocal |
| Explicit orthogonal witness and attained optimum | attainingMatrix_orthogonal, attainingMatrix_coordinates, attainingMatrix_bestPairError, exact_double_double |
| Determinant-weighted mean and strict comparison | volumeSamplingExpectation_eq, reciprocal_threshold_lt_samplingMean, bestPairError_lt_volumeSamplingExpectation |
| Spectrum (1/3, 1/3, 1, 1) | reciprocal_threshold_at_two, samplingMean_at_two |
| Positivity of the quotients, threshold identities and attaining squares | reciprocalError_pos, threshold_lt_half, threshold_pos, coefficients_at_threshold, abs_sum_eq_two_max, attaining_squares |
| Scaling: a common positive scalar multiplies both errors, and the normalization covers every spectrum (a, a, b, b) with 0 < a < b (paragraph after Theorem 1) | pairErrorOf, pairWeightOf, bestPairErrorOf, weightedErrorSum, weightSum, volumeExpectationOf, bestPairError_eq_of, volumeSamplingExpectation_eq_of, pairErrorOf_smul, pairWeightOf_smul, bestPairErrorOf_smul, volumeExpectationOf_smul, orbit_scaling, general_spectrum |

The definitions ending in `Of` take an arbitrary matrix; `bestPairError_eq_of` and
`volumeSamplingExpectation_eq_of` identify them with the orbit quantities above.

Lean proves the normalized case of Theorem 1 for every real q > 0.

## Outside the Lean project

### Cited from the literature
- The identity y_k = (k + 1)e_{k+1}(λ)/e_k(λ) is classical: Guruswami and Sinop; Fornace and Lindsey (paragraph "Volume sampling and strictness").
- Jacobi's complementary-minor identity det K_{I,I} = det K · det L_{J,J} (paragraph "Volume sampling and strictness").

### Reading of the source
- In Problem 4.7 of the Simons workshop report (Amsel et al., Section 4.2), x_k(λ) is the maximum over the real orthogonal orbit of diag(λ) of the least Nyström trace error over |I| = k, and y_k(λ) is its expectation under volume sampling (first paragraph).

### Argued in the note
- For every n and k, each diagonal entry of the Schur complement for an unselected j is det K_{I∪{j},I∪{j}}/det K_{I,I}, so Σ_I det K_{I,I} R_I = (k + 1)e_{k+1}(λ) and Σ_I det K_{I,I} = e_k(λ); equality of the minimum with the mean at a given K requires all R_I(K) to agree (paragraph "Volume sampling and strictness", first paragraph).
