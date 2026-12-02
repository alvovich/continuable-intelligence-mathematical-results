# A scalar target and the S-procedure

This Lean project accompanies [the mathematical note](../scalar-target-sdp.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `SDPCenter.lean`.

## Formal scope

| Declaration in SDPCenter | Verified statement |
|---|---|
| observation_adjoint, observation_row_isometry, strictly_feasible | The observation is a row isometry and the datum is strictly feasible. |
| mem_fiber_iff, target_image, target_center_iff | The actual Euclidean fiber is the right half disk. Its target image is [-4,5], with unique center 1/2 and radius 9/2. |
| firstBlock_source, secondBlock_source, row_matrix_apply | The matrices are the coordinate blocks of equation (12) for the stated observation and target. |
| feasible_iff, reducedObjective_le_of_feasible, feasible_of_unitWeight | Both PSD constraints reduce to scalar inequalities, and the scalar objective is tight at every admissible normalized weight. |
| exists_sdp_minimizer, normalized_weight_of_minimizer, minimizer_objective | The SDP attains its minimum and every optimizer has normalized weight in (5/6,1). |
| regularizer_iff, sdp_regularizer_below_center, strict_sdp_error_gap | The regularizer has the stated coordinates, its target is strictly below 1/2, and the SDP value strictly exceeds its squared worst-case error. |
| other_weights_attain_center | A feasible triple (25,5,5/6) gives a regularizer whose target is exactly the center. |
| firstBlock_posSemidef_iff, secondBlock_posSemidef_iff, worst_error_of_below_center | The two PSD blocks are equivalent to 9/s+16/c ≤ 1 and t ≥ d²/s, and the worst-case absolute error over the fiber of an estimate a ≤ 1/2 is 5 − a, attained at 5. |

## Outside the Lean project

### Cited from the literature
- For a compact nonempty convex fiber and a continuous scalar linear target, the center and radius follow from the minimum and maximum of the target on that fiber; the midpoint rule is standard in scalar optimal recovery, DeVore, Foucart, Petrova and Wojtaszczyk, Section 2.2 (paragraph "Scalar recovery").

### Reading of the source
- Foucart and Liao, Section 5, Question 3, ask whether the regularizer selected by their SDP (12) yields the Chebyshev center for a nonidentity target; in the example P is an orthogonal projector, the uncertainty map S of (12) is the identity, and the common kernel of their Theorem 2 is zero (Section 1, first paragraph).
- The proof of Theorem 2 of Foucart and Liao bounds the squared error by the SDP value; the strict gap shows that the final equality displayed in their (13) is in general an inequality (paragraph "A regularizer that attains the center").
- With the noise as an extra coordinate e and Λf + e = y, the example lies in the setting of the exactness criterion of Foucart and Hengartner, Theorem 5 and equation (20) (paragraph "A regularizer that attains the center").

### Scope
- The failure concerns selection by the SDP objective; the center and radius are two convex optimization problems for this model, and the example shows why the SDP-selected value can differ from the midpoint (paragraphs "A regularizer that attains the center" and "Scalar recovery").
