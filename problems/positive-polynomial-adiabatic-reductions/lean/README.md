# Positive polynomial representatives for finite-order adiabatic reduction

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
precompiled Mathlib files. The entry point is `AdiabaticPositivity.lean`.

| Module | Formal result |
| --- | --- |
| `AdiabaticPositivity.Repair` | The right-neighborhood matrix PSD repair, simultaneous linear matrix tests, exact preservation of affine constraints, and the equivalence between analytic and degree-at-most-`p+1` feasibility for a prescribed jet. |
| `AdiabaticPositivity.Coefficients` | Finite-support completion and preservation of the intertwining, left-inverse, and spectral factorization coefficient equations. |
| `AdiabaticPositivity.Choi` | The Choi matrix of a depolarizing map and the identity, trace preservation of normalized reset maps, and the scalar Kossakowski correction in orthonormal coordinates perpendicular to the vectorized identity. |
| `AdiabaticPositivity.Reset` | Trace, positivity and coefficient identities for the reset states, as well as uniqueness and failure of positivity of the degree-`p` truncation. |
| `AdiabaticPositivity.Dephasing` | Positivity of the two-qubit coherence blocks and the scalar residual identities. |
| `AdiabaticPositivity.Kossakowski` | The GKS form for an orthonormal traceless family, zero Choi compression of left and right multiplications, and the compressed Choi matrix equal to the Kossakowski matrix. In `compressed_choi_gksForm` the rows of `vecBasis F` are the conjugated vectorizations of the family `F`, so the compression `U Ch(G) Uᴴ` is the matrix of `Q Ch(G) Q` on `Ω^⊥` in the basis `vec(F_k)` when the family is a basis of the traceless matrices. |

## Note and Lean

All declarations are in the namespace `AdiabaticPositivity`; names written
`QE.…` are in `AdiabaticPositivity.QE`.

| Note | Lean declarations |
| --- | --- |
| Theorem 1, including the CPTP requirement on the reduction map and the degree bound `p` for a free reduction map | `positive_polynomial_adiabatic_jets`, `cptp_analytic_iff_polynomial`, `cptp_analytic_imp_polynomial`, `cptp_generator_analytic_imp_polynomial` |
| Paragraph after Theorem 1: additional coefficient identities, exact linear constraints, local injectivity | `repaired_affine`, `analytic_affine_coeff`, `SameJet.convolution`, `ReducesToOrder.congr`, `eventually_injective_of_leftInverse` |
| Lemma 2 | `eventually_repaired_all`, `eventually_repaired`, `lower_of_approximation`, `analytic_psd_coeff_hermitian`, `repaired_affine`, `analytic_iff_polynomial` |
| Section 3, Choi's theorem and complete positivity of block maps | `matrixCP_iff_choi`, `blockCP_iff_components`, `blockCP_iff_choi` |
| Section 3, the depolarizing direction: positive definite Choi blocks and exact trace preservation | `choi_reset`, `choi_mixed_component`, `strict_channel_reference`, `resetMap_trace`, `blockReset_preserves_trace` |
| Section 3, the Choi contribution of `X ↦ A X B*` | `choi_sandwich` |
| Section 3, the GKS representation: commutators and anticommutators have zero Choi compression, and the compressed Choi matrix in the vectorized orthonormal traceless basis equals the Kossakowski matrix | `leftMul`, `rightMul`, `leftMul_apply`, `rightMul_apply`, `choi_add'`, `choi_smul'`, `vecIn_one`, `star_omega`, `choi_leftMul`, `choi_rightMul`, `compress_vecMulVec`, `compress_choi_leftMul`, `compress_choi_rightMul`, `compress_choi_commutator`, `compress_choi_anticommutator`, `vecBasis`, `vecBasis_mulVec_omega`, `vecBasis_mulVec_vecIn`, `gksForm`, `gksForm_apply`, `compressed_choi_gksForm` |
| Section 3, the direct-sum generator criterion (3), necessity and sufficiency | `generatorTests_iff_cptpSemigroup`, `tests_of_cptpSemigroup`, `generatorTests_suffice` |
| Section 3, strict feasibility of the reference generator, the compressed matrix of a scalar reset, and the generator repair (4) | `compressed_referenceGenerator`, `choi_referenceGenerator_offDiag`, `choi_resetGenerator_offDiag`, `choi_resetGenerator_diag`, `compressed_reset`, `eventually_additive_projection_repair` |
| Corollary 3, the decision procedure | `QE.decideJetProblem_iff_analytic`, `QE.decideJetProblem_iff_algebraic_analytic`, `QE.compressed_psd_scaled_iff` |
| Theorem 4, the reset states, the reset semigroup, the exact reduction and the spectral gap | `reset_trace`, `reset_psd`, `resetMap_cp`, `resetEnd_mul_self`, `reset_exp_eq`, `reset_plant_cptp`, `resetPlant_scalar_reduction`, `resetPlant_fixed_gap`, `resetPlant_spectrum` |
| Theorem 4, the forced jet, failure of positivity in degree at most `p`, and the degree-`p+1` and exact representatives | `forced_scalar_reset_jet`, `polynomial_eq_of_jet`, `truncation_not_psd`, `forced_reset_truncation`, `scalar_reset_no_degree_p_cptp`, `degree_succ_reset_psd`, `scalar_reset_degree_attained`, `exact_reset_psd` |
| Section 5, the dispersive plant, the identities for `T` and `Q`, the residuals, CPTP injection, GKSL generator and the left inverse through degree two | `dispersiveJointPlant_on_blocks`, `actual_dispersive_sum`, `actual_dispersive_difference`, `dispersiveT_projection`, `dispersiveT_squared`, `actual_dispersive_intertwining_residual`, `dispersiveInjectionBlock_eq_first`, `dispersiveInjectionBlock_eq_second`, `coherence_block_psd`, `dephasing_normSq_le_one`, `dephasing_coherence_psd`, `dispersiveInjection_acceptance`, `dispersive_exp_eq_channel`, `dispersive_actual_generator_cptp`, `actual_dispersive_inverse_residual`, `dephasing_residual`, `dephasing_left_inverse_residual` |

## Outside the Lean project

### Cited from the literature
- The finite-dimensional GKSL characterization, Theorems 1 and 2 of Chruściński and Pascazio, used to read the compressed Choi test as the Kossakowski condition (Section 3, third paragraph).

### Reading of the source
- The order-`p` equations (1) in the notation of Grigoletto, Sarlette, Ticozzi and Viola, Section 4.3 and Appendix A.2; the coefficient equations for the first identity are their Eq. (23) (Section 1).
- The second-order dispersive formula of Azouit et al., Section 3.1.1, gives the dephasing generator of the example (Section 5, first sentence).
- Azouit et al. construct second-order Lindblad and Kraus representations for specific classes of couplings; Sarlette et al. give an all-order construction for a photon measurement model; Tokieda et al. show that some higher-order reductions have a positivity obstruction across gauge choices (Section 6, second paragraph).

### Scope
- Theorem 1 gives a finite-degree test for the existence of positive representatives at a specified order; exact invariance of a repaired range, exact spectral factorization and exact positive left-invertibility are separate conditions (Section 6, first paragraph).
- The degree bound tests feasibility among positive analytic representatives for the stipulated finite-order equations, and Corollary 3 tests it without fixing the polynomial degree to `p` (Section 6, second paragraph).

## Formal scope

`positive_polynomial_adiabatic_jets` proves the analytic and polynomial
feasibility equivalence for the prescribed physical jets. The channel
and semigroup tests are proved for the actual maps. The source includes
the degree ceilings, local injectivity, the reset sharpness and the
specific dispersive plant and residuals.

`decideJetProblem_iff_analytic` proves the executable QE test correct
for the original feasibility question. Coefficients with prescribed
real-algebraic values use finite exact codes.

## Quantifier elimination attributions

`RealAlgebraicQE/Syntax.lean` and `RealAlgebraicQE/Projection.lean`
adapt the accepted Forall LeanEval proof by Astrio Labs, with
benchmark syntax and support by Lean FRO, LLC (2026).
See [the upstream source](https://github.com/astrio-labs/forall-lean-eval/tree/7650b121f37adc88b413f9fdffb52d951f13dff9/proofs/rcf_quantifier_elimination).
The imports, style, and licence pointers were adapted for this distribution.

### Upstream attribution notice
Forall LeanEval
Copyright 2026 Astrio Labs

This repository includes benchmark material from leanprover/lean-eval.
Copyright 2026 Lean FRO, LLC
Licensed under the Apache License, Version 2.0.

The Submission.lean files replace upstream starter placeholders with the
accepted Forall (Astrio) proofs. Files under Submission/ provide the accepted
proof development. The proof files are unchanged from the original accepted
submission commit c1a049be4d9d780b73b1a2552ebb764e67497f49.

Benchmark statements, support files, and dependency locks retain their original
attribution. See third-party/README.md for their source revisions.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Astrio, Inc.

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

```
