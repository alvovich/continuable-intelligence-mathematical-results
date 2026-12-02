# Atomic dual certificates for ternary sextics

This Lean project accompanies [the mathematical note](../atomic-dual-ternary-sextics.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `ToricDualSextics.lean`; the module `ToricDualSextics/Endpoints.lean`
checks the chart comparison, the point at infinity and the two endpoints of Proposition 2.

## Atomic certificates at the ternary-sextic level

`ternary_sextic_atomic_dual_exact` gives the projective and Euclidean
closure identities and the exact dual criterion on the sextic space.
`dimension_lifted_atom_span` establishes the dimension of the span
of the actual unit-atom matrices.

`rational_sextic_dual_decision` and `exists_sextic_dual_decision`
verify correctness of the executable test on rational coefficients
and finite codes isolating real-algebraic values.

`sexticSeparator_nine_unit_atoms`, `sexticSeparator_rational`,
`sexticSeparator_motzkin_value`, and
`sexticSeparator_no_positive_measure` verify the separating certificate
and its consequence for the original sphere.

| Note | Lean declarations |
| --- | --- |
| Theorem 1: the six equations cut out the projective locus; real and complex affine closures | `closure_iff_equations`, `real_locus`, `complex_locus`, `complexProjectiveClosureCone_iff_equations`, `real_mem_complexProjectiveClosureCone_iff_equations`, `LevelFour.realProjectiveLocus_eq_closure` |
| Proposition 2: dual criterion with at most 46 unit atoms; closedness of the atom cone; trace pairing | `gram_pairing`, `dualC4_iff_liftedDualCone`, `isClosed_hull_of_compact_normalized`, `bounded_atoms`, `dualC4_iff_atomic46`, `sexticDualC4_iff_atomic46` |
| Dimension 46 of the atom span (19 + 21 + 6) | `rawProductValues_span_top`, `unit_liftedAtoms_span`, `dimension_lifted_atom_span` |
| Finite real-algebraic test decided by quantifier elimination | `decideAtomic46_correct`, `decideDualC4_correct`, `exists_algebraic_dual_decision`, `exists_sextic_dual_decision`, `rational_sextic_dual_decision` |
| Nine-atom certificate: R, H, R > 0, actual prefixes, normalization to unit atoms | `residual_values`, `residual_pos`, `point_equations`, `weight_nonnegative`, `sexticSeparator_nine_unit_atoms` |
| Theorem 3: the moment table, L in the dual, the Motzkin value and no positive representing measure on the sphere | `signed_moments`, `certificate_matrix`, `separator_in_dual`, `sexticSeparator_rational`, `sexticSeparator_inDualC4`, `motzkin_value`, `motzkin_nonnegative`, `sexticSeparator_motzkin_value`, `no_positive_measure_representation`, `sexticSeparator_no_positive_measure` |
| On p_0 ≠ 0 the first four equations of (1) and the four homogenized chart equations q_1, …, q_4 of Goel, Hess and Kuhlmann (Z_0Z_3 = Z_1², Z_0Z_4 = Z_1Z_2, Z_0Z_5 = Z_2², Z_0Z_6 = Z_1Z_3) have the same zero set | `FirstFourEquations`, `ChartEquations`, `firstFour_iff_chart`, `firstFour_chart_zeroSet` |
| At infinity both systems vanish at e_3 + e_5, which the fifth and sixth equations exclude | `pointAtInfinity`, `pointAtInfinity_spec` |
| Veronese endpoint: unit atoms m(x)/‖m(x)‖₂ with x on the original sphere give a positive sextic moment representation with weights divided by ‖m(x)‖₂² | `exists_cubic_split`, `sextic_eq_span`, `sextic_functional_ext`, `cubicVector`, `sqNorm`, `veronese_endpoint` |
| Full projective-space endpoint: the cone of p pᵀ over all unit vectors p ∈ ℝ¹⁰ is the positive semidefinite cone | `fullAtomicCone`, `mem_fullAtomicCone_iff` |

## Outside the Lean project

### Reading of the source

- The dual description in Section 3.2 of Goel, Hess, and Kuhlmann (arXiv:2411.06468) asks for an explicit moment interpretation of the cones C_i^∨ (first paragraph).
- The prefix condition is the first-seven-coordinate condition in the definition of V_i in that paper, and C_4 = G(P) (Section 1.1 and Section 1.2, first paragraph).
- The four homogenized chart equations are the quadratic forms q_i = Z_0 Z_{n+i} − Z_{s_i} Z_{t_i}, i = 1, …, 4, whose dehomogenizations q_i(1, Z_1, …, Z_k) define the affine charts K_i of Goel, Hess, and Kuhlmann (Adv. Geom. 2024); for ternary sextics they are Z_0Z_3 − Z_1², Z_0Z_4 − Z_1Z_2, Z_0Z_5 − Z_2² and Z_0Z_6 − Z_1Z_3 (paragraph after Theorem 1).
- The relation p_3 p_5 = p_4^2 already appears in the level-three description of Goel, Hess, and Kuhlmann (Adv. Geom. 2024), Section 3 (paragraph after Theorem 1).
- The projective evaluation argument of Blekherman, Smith, and Velasco, Lemma 2.1, applies to the dual criterion (proof of Proposition 2).
- The Motzkin nonmembership in C_4 already follows from Goel, Hess, and Kuhlmann (Adv. Geom. 2024), Theorem 4.2, and (SIAM J. Appl. Algebra Geom. 2025), Theorem B; Iliman and de Wolff give a rational separator from the SOS cone (paragraph after Theorem 3).

### Scope

- The six equations assert a set-theoretic description (paragraph after Theorem 1).
- The separator here is certified by positive atoms on the intermediate projective locus and by the full ternary-sextic product identities (paragraph after Theorem 3).

### Argued in the note

- The defining ideal of the affine cone is the kernel of the substitution homomorphism for the first seven coordinates, with the tails free, and this kernel is spanned by binomial differences with the same substituted exponent (paragraph after Theorem 1).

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
