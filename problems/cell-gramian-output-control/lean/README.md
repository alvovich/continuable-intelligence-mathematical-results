# A finite-amplitude reachability bound for selected quantum controls on a fixed grid

SOTA PROJECT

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
precompiled Mathlib files. The entry point is `QuantumOutputControl.lean`.

| Passage in the note | Lean declarations |
| --- | --- |
| Fixed-cell Gramian and right inverse, (1) and Theorem 1 | `cell_gramian_entry`, `cell_right_inverse`, `right_inverse_eq_pinv`, `right_inverse_energy`, `right_inverse_minimal`, `right_inverse_norm_bound`, `physical_amplitude_energy`, `cell_amplitude_exact`, `cell_amplitude_bound` |
| Duhamel and observable bounds, (3) and (4) | `propagator_displacement`, `integrated_norm_product`, `propagator_quadratic`, `observable_remainder_bound`, `unit_state_observable`, `output_vector_quadratic` |
| Output ball and optimized clipping, Theorem 1 | `finite_euclidean_ball_fixed_point`, `continuous_cell_right_inverse`, `finite_cell_box_reachable`, `clipping_radius_optimal` |
| Scalar cell variance and mesh constant, Proposition 2 | `centered_integral`, `cell_variance_identity`, `cell_variance_mesh_bound` |
| Positive definiteness of the cell Gramian exactly when the cell averages span, after (1) | `gramian_posDef_iff_range`, `cell_gramian_posDef_iff_cellMeans_span` |
| Endpoint derivative by variation of constants and continuity of the endpoint map, proof of Theorem 1 | `physical_endpoint_hasFDerivAt`, `first_order_integrated_eq_cellMatrix`, `cell_evolution_terminal_continuous`, `continuous_actualTerminalOutput` |
| Unrestricted continuous-time selected controls, paragraph after Theorem 1 | `continuousRightLift_synthesis`, `continuousRightLift_energy_le`, `unrestricted_endpoint_quadratic`, `unrestricted_output_reachability`, `unrestricted_schrodinger_output_reachability` |
| Matrix Gramian variance identity (5) and mesh bound (6), Proposition 2 | `cell_gramian_variance_identity`, `cell_gramian_variance_norm_bound`, `cell_gramian_mesh_width_bound` |
| Pauli kernels, continuous and cell Gramians and unique optima of the three-qubit example, Section 3 | `actual_five_pauli_kernels`, `actual_pauli_cell_average`, `actual_pauli_continuous_gramian_exact`, `actual_pauli_cell_gramian_eq`, `actual_pauli_continuous_unique_optimum`, `actual_pauli_cell_unique_optimum`, `actual_pauli_weighted_positive_but_top_two_singular`, `actual_tensor_propagator_factorization`, `two_channel_actual_observable_invariant` |
| Exact four-cell ranking and invariant observable, Section 3 | `grid_kernel_averages`, `witness_cell_gramian_exact`, `weighted_cell_gramian_determinant`, `exact_cell_top_weights`, `weighted_positive_but_top_two_singular`, `retained_hamiltonian_commutes`, `missing_terminal_expectation` |
| The scalar constant 1/12 is attained by an affine function of slope L_j on one cell, Proposition 2 | `affine_cell_variance_eq` |
| A lower eigenvalue bound g_0 of the selected continuous Gramian gives w = g_0 − Σ_{I,j} L_j² h_I³/12, paragraph after Proposition 2 | `abs_quadratic_le_opNorm`, `quadratic_lower_of_opNorm_sub`, `cellKernelGramian_eq_gramian`, `cell_gramian_lower_of_continuous` |
| A symmetric approximation Ĝ_cell with ‖G_cell − Ĝ_cell‖_op ≤ ε gives w = λ_min(Ĝ_cell) − ε, paragraph after Proposition 2 | `lambdaMin`, `lambdaMin_hasEigenvalue`, `lambdaMin_le_of_hasEigenvalue`, `lambdaMin_mul_le`, `lower_bound_of_symmetric_approximation` |
| Upper bounds on the row norms in (2) suffice for the radius of Theorem 1, and ‖k̄_{Ij}‖_2 ≤ M_{Ij} gives the row bound M_{Ij}/w, paragraph after Proposition 2 | `norm_inv_gramian_mulVec_le`, `cellAmplitudeRowNorm_le`, `physical_cell_box_reachable_of_row_bounds`, `physical_cell_box_reachable_of_average_bounds` |
| Each pair of channels lacks at least one of the three output blocks, Section 3, last paragraph | `pair_cell_gramians_eq`, `pair_cell_gramians_missing_block`, `pair_cell_gramians_singular` |

`fixed_cell_output_reachability` proves the reachable output ball for the
literal Schrödinger dynamics, with each physical amplitude constrained
by its original cell bound. The project derives the endpoint estimates,
constructs the unrestricted continuous-kernel lift, verifies the matrix
Gramian mesh estimate and the certificates for w and for the row bounds after
Proposition 2, and derives the three-qubit example from its Pauli
Hamiltonians.

## Outside the Lean project

### Reading of the source

- The endpoint derivative is written as in Yaegashi, Sato and Ohki, Section 2.2 (Section 1, third paragraph).
- Maximizing the log-determinant on the interior is the V-CAS objective of Yaegashi, Sato and Ohki, Section 3.3 (Section 3, second paragraph).
- The source cautions that ranking by the continuous weights need not solve the discrete selection problem, Section 5.2 (Section 3, third paragraph).
- The scoring quadrature of Yaegashi, Sato and Ohki, Sections 4.3–4.4, approximates the continuous Gramian, and their propagation and truncation bounds exclude quadrature error (paragraph after Proposition 2).
- The unrestricted derivative and minimum-energy principle are already in Yaegashi, Sato and Ohki, Sections 2.2–2.3; the continuous multiobservable Gramian for a single control appears in Chakrabarti, Wu and Rabitz, Section III; related methods are Frankowska's inverse theorems, Duca, Proposition 2.2, and Bournissou, Theorem 1.2 and Proposition 4.5 (paragraph 'Relation to earlier results').

### Scope

- Units with ħ = 1; the total control may be required to use the prescribed cells and channels, with the nominal control satisfying those restrictions; an absolute actuator box is handled by the essential infimum of the symmetric slack in each cell (Section 1).
- Applying the certificate to the twelve-cell box of Yaegashi, Sato and Ohki, Appendix C.2.4, requires certified approximations of the cell averages and their Gramian (paragraph after Proposition 2).
