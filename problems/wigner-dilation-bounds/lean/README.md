# Commuting dilation bounds for GUE tuples

SOTA PROJECT

This project checks the operator dilation bounds, the Gaussian
limit statements, and the attained periodic-frame energy in the note.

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
precompiled Mathlib files. The entry point is `WignerDilation.lean`.

## Statement map

The declarations below are in WignerDilation.OperatorProofs except
where an explicit qualified name is given.

| Claim in the note | Declaration |
| --- | --- |
| Finite trace and upper-scale bounds and Hilbert-space quadratic effects | `quadratic_joint_effects_and_dilation_bounds` |
| Equivalence of positive sign effects and commuting normal compression | `hasNormalDilation_iff_operatorJoint` |
| Binary marginals, finite commuting projections and attained smooth-frame energy | `WignerDilation.joint_attainment_dilation`, `WignerDilation.squareSumEffects_attainment_dilation` |
| Exact semicircular constant and strict cube containment for d > 1 | `semicircular_half_dilation_constant`, `ones_not_mem_semicircular_generatedMatrixRange` |
| The three scalar limits for the normalized Gaussian coordinates | `ae_gue_scalar_limits` |
| Almost-sure dilation interval and the all-level directed lower bound | `ae_gue_exact_dilation_interval` |
| Almost-sure norm convergence of Hermitian matrix-affine pencils | `ae_tendsto_norm_gueAffinePencil` |
| Hausdorff convergence simultaneously at every fixed positive matrix level | `ae_half_gue_matrixRange_hausdorff` |
| The bounds (4) for any sequence with the three displayed scalar limits | `matrix_dilation_constant_limit_bounds` |

## Outside the Lean project

### Cited from the literature
- Y/r is equivalently a simultaneous compression of commuting self-adjoint unitaries, as observed by Gerhold, Scherer and Shalit, Remark 2.8 (Section 1, first paragraph).
- The lower bound of Proposition 1 also follows from the random robustness estimate of Designolle, Farkas and Kaniewski, Appendix E.3, equation (165), applied to the binary effects (I ± X_i/‖X‖)/2 (proof of Proposition 1).
- The upper bound of Proposition 1 also follows from the matrix-diamond criterion of Bluhm and Nechita, Theorem 5.3(2) (proof of Proposition 1).
- The norm convergence theorem of Haagerup and Thorbjørnsen and the square-sum norm of Gerhold and Shalit, Lemma 5.3, give the limits of M(X^(N)) and of the square-sum norm (proof of Theorem 2).
- Fixed-level convergence of matrix ranges is the Wigner case of Gerhold and Shalit, Theorem 3.2; the containment of the semicircular matrix range in the minimal matrix cube is also a consequence of their Lemma 5.1 (proofs of Theorems 2 and 3).

### Reading of the source
- The trace witness of Proposition 1 is the collinear trace witness used for random binary observables by Bluhm, Lancien and Nechita, Sections 2.3 and 4 (proof of Proposition 1).
- For Z_i equal to symmetries divided by √d, the effects (3) reduce to Designolle's quadratic parent, Section IV.1, equation (22) (proof of Proposition 1).
- Theorem 2 addresses the Wigner limit proposed by Gerhold, Scherer and Shalit, Remark 2.8, interpreted for arbitrary fixed arity; their Haar unitary pair experiments concern a different ensemble; the directed distance is theirs, Section 1.1 (paragraph after Theorem 2; Theorem 3).
- The Lean upper pencil bound follows the Fock-space method of Bandeira, Kunisky, Nizić-Nikolac, Pesenti and Wang, Sections 2.1–2.2 and 4.2–4.3 (paragraph "Lean verification").

### Argued in the note
- If all signed sums of a Hermitian tuple B have norm at most one, averaging their squares gives Σᵢ Bᵢ² ⪯ I, and operator Cauchy–Schwarz gives ‖Σᵢ Bᵢ ⊗ Zᵢ‖ ≤ 1 under Σᵢ Zᵢ² ⪯ I, which is the route to the upper bound through the matrix-diamond criterion (proof of Proposition 1).
