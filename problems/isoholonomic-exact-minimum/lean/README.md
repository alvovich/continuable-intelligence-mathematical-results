# Verify the isoholonomic results in Lean

With [Elan](https://github.com/leanprover/elan) and Git installed, open a terminal in this directory and run:

```sh
lake exe cache get
lake build
```

The first command downloads the pinned Lean toolchain, mathlib dependencies, and available precompiled mathlib files. The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`. It needs internet access for the first setup and does not need another source checkout.

The entry point is `IsoholonomicVerification.lean`. The build checks the exact attained minimum of squared length at prescribed holonomy in every positive codimension, the original length-gap bound and attainment threshold, and the periodic-frame energy inequality. It also checks the derivative-weighted Fourier identity, its four-mode specialization, the ranks of the extreme coefficients, the energy calculation in adapted bases, and the explicit four-mode frame. It checks the exact threshold N = 2n − k, the minimum 3π² for the gate −I₂ in dimension three, and the projective example: the minimum 20π²/9 over the candidate cuts and the square 16π²/9 of the projective bound of Sönnerborn's Eq. (30).

The entry point checks that the listed Lean declarations do not depend on `sorryAx` and reports their axioms.

## Correspondence with the note

| Note | Lean declarations |
| --- | --- |
| Theorem 1, the attained minimum (1) at a fixed initial frame in positive codimension | `Isoholonomic.ExactLength.exactMinimumStatement`, `Isoholonomic.ExactLength.candidateSq_mem_lengthSqSet`, `Isoholonomic.ExactLength.canonicalEnergyLower` |
| Theorem 1, only the identity gate when N = n | `Isoholonomic.Frames.IsoholonomicInvariance.holonomy_eq_one_of_card_eq`, `Isoholonomic.Frames.IsoholonomicSourceClass.holonomy_eq_one_of_card_eq_any_interval` |
| Endpoint control, existence of an energy minimizer and the time change | `IsoholonomicDirectMinimizer.exists_energy_minimizer_of_equicontinuity`, `Isoholonomic.Frames.IsoholonomicTimeChange.time_change` |
| The form of a minimizer, normal or abnormal multiplier and the abnormal reduction | `Isoholonomic.ControlMultiplier.normal_or_abnormal`, `Isoholonomic.AbnormalReduction.gate_fixes_of_endpoint`, `Isoholonomic.NormalControl.matrix_trajectory_eq` |
| Interlacing lower bound, chain cost identity (3) and the phase costs | `Isoholonomic.Foundation.matrixCompression_interlacing`, `Isoholonomic.SpectralChain.traceDifference_eq`, `Isoholonomic.SpectralChain.phase_cost_le`, `Isoholonomic.SpectralChain.sum_symmetricPhaseCost_le_of_spectral_data`, `Isoholonomic.SectorLowerBound.scalar_sector_lower_bound` |
| Balanced counts and the cyclic assignment minimize the pair cost | `IsoholonomicPartition.balanced_pair_count_minimal`, `IsoholonomicPartition.pair_weight_interval_sum`, `IsoholonomicPartition.roundRobin_minimizes_pairCost`, `IsoholonomicPartition.roundRobin_pairCost_isLeast` |
| Attainment, the Hermitian block with prescribed interlacing spectrum | `Isoholonomic.Foundation.exists_isometry_of_strict_interlacing`, `Isoholonomic.Frames.IsoholonomicHomogeneous.exists_codimension_one_phase_loop_with_speed` |
| Paragraph after Theorem 1, the pair sum is empty for d ≥ m and positive for 0 < d < m, and with m = n − k the exact threshold N = 2n − k | `Isoholonomic.ExactLength.pairSum_eq_zero_of_length_le`, `Isoholonomic.ExactLength.pairSum_pos_of_lt_length`, `Isoholonomic.ExactLength.length_nonunitPhases`, `Isoholonomic.ExactLength.candidateSq_eq_single_iff` |
| Theorem 2, the source-form gap with the first excluded phase, the threshold N ≥ 2n − k and attainment | `Isoholonomic.Frames.IsoholonomicSourceForm.isoholonomic_gap_source_form`, `Isoholonomic.Frames.IsoholonomicSourceClass.bound_attained_iff_any_interval`, `Isoholonomic.Frames.IsoholonomicInvariance.horizontalLoop_frame_change` |
| Section 2.1, Fourier energy identities (5)–(7), the equality case and the two-mode frames | `Isoholonomic.Frames.FrameEnergy.matrix_energy_bound`, `Isoholonomic.Frames.DimensionPenalty.frame_excess_estimate`, `Isoholonomic.Frames.C1FrameEnergy.matrix_energy_and_minimum_dimension`, `Isoholonomic.Frames.TwoModeFrames.energy_attainment` |
| Theorem 3, harmonic conditions, cross identities (9), ranks of the extreme coefficients, energy of the window and the explicit frame | `Isoholonomic.Frames.CircleCorrelation.hasSum_connection_shifted`, `IsoholonomicVerification.FourMode.conditions_of_frame`, `IsoholonomicVerification.FourMode.cross_identities`, `Isoholonomic.Frames.FourierRigidity.endpoint_ranks_of_conditions`, `IsoholonomicVerification.FourMode.frame_energy_of_window`, `IsoholonomicVerification.FourMode.aligned_endpoint_weights`, `IsoholonomicVerification.FourMode.aligned_excess`, `IsoholonomicVerification.FourMode.witness_conditions`, `IsoholonomicVerification.FourMode.witness_excess`, `IsoholonomicVerification.FourMode.exists_four_mode_frame` |
| Section 3, Theorem 1 gives the minimum 3π² for N = 3, n = 2 and Γ = −I₂ | `Isoholonomic.ExactLength.nonunitPhases_neg_one`, `Isoholonomic.ExactLength.candidateSq_half_half`, `Isoholonomic.ExactLength.minimum_neg_one_three_two` |
| Section 4.1, example Γ = diag(1, ω, ω²), N = 4, n = 3: at each candidate cut λ⁻¹Γ, λ ∈ spec Γ, the nonzero phases are 1/3, 2/3, the single terms sum to 4/9, the pair term is 1/9, and the minimum of M_{4,3}(λ⁻¹Γ) over the cuts is 20π²/9 | `Isoholonomic.ExactLength.nonunitPhases_cut_cubeGate`, `Isoholonomic.ExactLength.single_and_pair_third`, `Isoholonomic.ExactLength.minimum_cuts_cubeGate` |
| Section 4.1, last sentence, the projective lower bound of Sönnerborn's Eq. (30) has square 16π²/9 in this example | `Isoholonomic.ExactLength.cubePhases_spec`, `Isoholonomic.ExactLength.projectiveBoundTerm_cube`, `Isoholonomic.ExactLength.projectiveBound_cube` |

## Outside the Lean project

### Reading of the source
- Sönnerborn, Sections IV.B and VI of the 2024 paper, established the isoholonomic bound for a prescribed gate and asked whether it remains tight in ambient dimension N < 2n − k (first paragraph after the abstract).
- The endpoint formulation is the complex Stiefel control problem of Autenried and Markina, Section 5.1; its normal exponential form also appears in Tanimura, Nakahara and Hayashi, Section 4.3 (paragraph The form of a minimizer).
- The two-mode construction recovers the attaining construction of Sönnerborn, Section VI of the 2024 paper and Section IV of the 2025 isoholonomic-inequality paper (Section 2.3).
- The value 3π² for N = 3, n = 2, Γ = −I_2 also follows from D'Alessandro, Sheller and Zhu, Section 4.3, Eq. (17) and Example 4.3 with x = 1/2, after completing the lift to SU(3) with ‖U*U′‖ = √2 ‖F′‖ (Section 3, first paragraph).
- The projective setting is that of Sönnerborn's projective paper, Section III.E, and the mixed-state problem is that of Sönnerborn's cyclic-systems paper, Remark 7, with the metric of its Eq. (64) (Section 4).

### Argued in the note
- Theorem 1: the attaining lift can be chosen smooth with constant speed and a smooth periodic projection (Theorem 1).
- Theorem 2, inequality (4), for every s = 1, …, r with the constant √s, through the Ky Fan trace bound (8) and S_s ≤ √(sη) + (3/2)η (Theorem 2; Section 2.2).
- For N = 3, n = 2 and Γ = −I₂ the classical squared bound is 2π² and inequality (4) with s = 1 gives ℓ² ≥ 22π²/9 (Section 3, first paragraph).
- Theorem 3: reduction of every solution to the adapted bases a, e, d and α/‖α‖, β/‖β‖, hence ‖A‖² = ‖D‖² = 1/16 for every frame, constant squared speed 3π² and length √3π for every corresponding horizontal lift (proof of Theorem 3).
- Projective holonomy: for N > n the exact squared minimum in the projective class [Γ] is the minimum over λ in spec Γ of M_{N,n}(λ⁻¹Γ), by concavity between phase cuts and continuity at the cuts (Section 4.1).
- Two eigenspaces of complementary dimensions: γ = (det Γ)⁻¹ and L²_min = (p + q) M_{N,N−1}(Γ) (Section 4.2).
