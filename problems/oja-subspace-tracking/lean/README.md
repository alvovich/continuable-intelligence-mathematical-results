# Oja subspace tracking in a moving eigenframe

This Lean project accompanies [the mathematical note](../oja-subspace-tracking.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `OjaSubspaceTracking.lean`.

## Formal scope

The import for this library is OjaSubspaceTracking.

| Declaration | Statement checked |
| --- | --- |
| `oja_stiefel`, `oja_linear_lift`, `columnSpace_mul_of_right_inverse` | Preservation of the Stiefel constraint, the derivative of the right-multiplied frame, and invariance of its column space under invertible right multiplication |
| `moving_frame_equation`, `graph_equation`, `graph_chart_persistence` | Exact moving-frame and Riccati identities, and equality of the reconstructed and original linear flows with a two-sided inverse for the leading block |
| `graph_energy_bound`, `graph_tracking` | Squared Frobenius differential inequality, forward invariance of the closed graph ball, and an exponential tracking bound on every compact interval of the graph solution |
| `norm_mulVec_le_frobenius`, `graph_plane_distance` | The Euclidean matrix-vector bound and the condition-number bound on distance to the leading plane for each graph vector |
| `shear_diagonalizes`, `shear_inverse`, `rescaled_shear_gram_differs` | The rank-one diagonalization and the change of Gram matrix even after independent nonzero eigenvector rescalings |
| `transient_first_equation`, `transient_second_equation`, `transient_energy_derivative`, `transient_energy_exits` | Exact transverse solutions, their positive energy derivative, and exit from any positive energy threshold from strict interior data |
| `uniform_tracking_of_moving_dominant_subspace`, `global_moving_oja_chart`, `exists_global_oja`, `exists_global_graph` | Theorem 1: global Oja and graph trajectories on the original data, the uniform ball, the exponential Frobenius estimate (A3) and the physical angle bound |
| `directedPlaneSine_eq_projection_norm`, `directed_sine_le_frameConditionNumber` | Section 1: d(L, E) as the norm of (I − P_E)P_L and the condition-number comparison of distances |
| `physical_initial_chart`, `isUnit_leading_block_of_angle_lt_one`, `guaranteed_frobenius_radius` | Paragraph A physical initial neighborhood: the pulled-back subspace is a graph, ‖Z_0‖_F ≤ √r u/√(1 − u²), and the radius R = η/κ |
| `tracking_from_exact_alignment`, `frameConditionSup_nonneg`, `exactAlignment_bound_le`, `exactAlignment_bound_isBigO` | Paragraph A physical initial neighborhood, last sentence: from exact alignment the angle is at most κb/μ, at most (2κb/g)ε once 2εk(2 + R) ≤ g, so O(ε) for a fixed frame and R |
| `principal_frames_difference_le`, `aligned_compression_bound`, `exists_aligned_compression_bound` | Paragraph Aligned reduced generators: ‖U_1 − Q_1‖ ≤ √2 sin θ_max and the compression bound 2√2 ‖A‖ d(ran U, E_+) |
| `shearSlope_equation`, `shearSlope_residual_equation`, `sinusoidal_shear_tracking`, `shear_gram_off_diagonal` | Section 2, first example: the slope and graph equations and the bound on \|Z(t)\| |
| `transientFrame_det`, `transient_frame_diagonalizes`, `transient_charDet`, `transient_eigenvalue_iff`, `transientEigenvalues_injective`, `transient_gap_eq_one` | Section 2, second example: A = diag(1, B) is diagonalized by an invertible frame with eigenvalues 1, 0, −1, these are the only eigenvalues and are distinct, and the gap is one |
| `transient_energy_grows`, `transient_physical_sine_exits` | Section 2, second example: the physical sine strictly exceeds its initial value and exits a prescribed ball from interior data |
| `continuous_oscillatoryShear`, `oscillatory_shearSlope_tends_to_zero`, `oscillatory_shear_has_unbounded_speed`, `oscillatory_shear_physical_limsup` | Section 2, third example: w(t) → 0, no uniform velocity bound, and limit superior 1/√2 of the angle sine |

`uniform_tracking_of_moving_dominant_subspace` constructs the global
Oja and graph trajectories on the original data. It verifies the
uniform ball, exponential Frobenius estimate and physical angle.
The original physical radii, oscillatory shear and transverse
exit are proved with the original time dependence. The compression
proof uses the principal-frame representation.

## Outside the Lean project

### Cited from the literature
- The linear lift of the Oja flow and the Riccati equation of a Grassmann chart, Tsuzuki and Ohki, Theorem 12, and Ledoux, Malham and Thümmler, Corollary 1 and Section 4.3 (Section 1, first paragraph); `oja_linear_lift` and `graph_equation` prove the steps used.

### Reading of the source
- Ohki's Theorem 3 gives a neighborhood-tracking result with a constant eigenframe Gram matrix and a time-independent set of pulled-back target frames; the paragraph following that theorem leaves extensions beyond its hypotheses open (Section 1, first paragraph).
- The time-dependent Oja reduction of Casanova, Ohki and Ticozzi, Section 6, freezes the generator on each update interval and uses the steady Oja subspace for that frozen generator (paragraph Aligned reduced generators).

### Scope
- Changing ε only rescales the excursion time in the second example (Section 2, second example).
