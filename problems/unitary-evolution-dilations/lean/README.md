# Verify the unitary dilation criterion in Lean

With [Elan](https://github.com/leanprover/elan) and Git installed, open a terminal
in this directory and run:

```sh
lake exe cache get
lake build
```

The project uses Lean 4.33.1 and the exact mathlib and transitive dependency
revisions in `lake-manifest.json`. First-time setup needs internet access to
obtain the toolchain and dependencies. The first command fetches available
precompiled mathlib files. If the cache is unavailable, `lake build` can
compile the dependencies from source.

The entry point is `UnitaryDilation.lean`. In the namespace `UnitaryDilation`,
the main declarations are:

| Declaration | Statement |
| --- | --- |
| `hasUnitaryDilation_iff_continuousAdjointSlices` | A jointly strongly continuous contractive evolution family admits a strongly continuous unitary evolution dilation with one fixed isometric embedding exactly when every final-time adjoint slice is strongly continuous. |
| `hasUnitaryDilation_iff_jointAdjointContinuity` | A jointly strongly continuous contractive evolution family admits a unitary evolution dilation exactly when the adjoints are jointly strongly continuous. |
| `hasUnitaryDilation_of_finiteDimensional` | Every such contractive family on a finite-dimensional Hilbert space has a dilation. The dilation space may be infinite-dimensional. |
| `exists_finiteDimensional_unitaryDilation_iff` | A strongly continuous evolution family on a finite-dimensional Hilbert space admits a unitary evolution dilation with a fixed isometric embedding into a finite-dimensional space exactly when all its transitions are unitary. |
| `unitary_of_finiteDimensional_dilation` | A unitary evolution dilation with a finite-dimensional space forces unitary transitions for any Hilbert source admitting the embedding. |
| `exists_contractive_evolutionFamily_without_unitaryDilation` | For every positive time horizon, the explicit translation and projection family on Lebesgue `L²(ℝ)` gives a counterexample to Problem 7.4 of [arXiv:2501.16314v4](https://arxiv.org/html/2501.16314v4#S7.SS2). |
| `adjoint_stronglyContinuousOn_of_unitary`, `adjoint_continuousOn_of_hasUnitaryDilation`, `chronologicalGram_posSemidef`, `featureFlip_mem_unitary`, `continuous_featureFlip` | Necessity through the unitary adjoint identity; positivity of the reflected kernel on finite grids; the self-adjoint unitaries W_t and their strong continuity (proof of Theorem 1). |
| `isEvolutionFamily`, `isContractiveOn`, `T_sot`, `adjoint_T_zero`, `norm_le_adjoint_T`, `adjoint_not_continuousOn` | The translation and projection family composes, is contractive and jointly strongly continuous, and its final-time adjoint slice is discontinuous at zero (Section 2). |

The criteria are in `UnitaryDilation/Criterion.lean`,
`UnitaryDilation/StrongStar.lean`, and `UnitaryDilation/FiniteTarget.lean`.
The counterexample is in `UnitaryDilation/Counterexample/Witness.lean`.
These results cover real and complex Hilbert spaces. The build audits the transitive axioms of
the listed theorems, the sufficiency construction, the kernel positivity
lemma, and the witness specification. It allows only `propext`,
`Classical.choice`, and `Quot.sound`.

## Outside the Lean project

### Cited from the literature
- The convex-linear extension of Dugundji extends continuous orbit functions from a compact image to the compact group (Section 3, paragraph after Theorem 3).

### Reading of the source
- Problem 7.4 of Dahya, arXiv:2501.16314v4, Section 7.2, asks for a representation T(t, s) = r*U(t, s)r with a fixed linear isometry r and a strongly continuous unitary evolution family U (Section 1, first paragraph).
- The adjoint condition parallels the strong-* condition in Dahya's second free-dilation theorem, arXiv:2501.16314v6, Theorem 1.12; the ambient-space criterion extends the obstruction of Mielke, Peletier and Zimmer, Appendix C.1, for stationary contraction semigroups (paragraph after Theorem 1; paragraph after Corollary 2).
- Theorem 3 gives the conclusions of Dahya, arXiv:2508.07511v3, Theorem 1.8(a)–(b), on compact intervals under the strong-continuity assumption of his Remark 6.2, and the corresponding conclusions of his Theorem 1.9 (Section 3, first paragraph).
- The channel dilation model is that of Dahya, arXiv:2508.07511v3, Theorem 1.7(c) and Remark 6.4; the geometric-growth conditions are his Definitions 1.5–1.6; Theorem 5 is a negative answer to the indivisible fixed-environment counterpart of his Theorem 1.9 and Remark 6.4 (Section 4).
- Dahya's Choi–Cholesky construction, arXiv:2603.19444v2, Theorem 1.2 and Remarks 1.3 and 3.2, gives a Borel choice of dilation and discusses a continuous choice; Shirokov showed that pointwise trace-norm convergence need not admit strongly convergent unitary lifts (Strong convergence of quantum channels, Section 6.2, Corollary 3) and gave criteria for sequences that admit them (Strong* convergence of quantum channels, Theorem 1) (Section 4.3, first paragraph).

### Scope
- The next question is the divisible case under geometric growth (paragraph after Theorem 4).
- For the qubit example each A(t, s) is a smooth pointwise lift with trivial environment; the obstruction is to a strongly continuous choice obeying the evolution law; the finite-dimensional Choi-matrix choice is for individual channels (Section 4.3).

### Argued in the note
- The grid identity DGD* = diag(I, I − F₁F₁*, …, I − FₙFₙ*) for the reflected kernel (proof of Theorem 1, equation (1)).
- On each grid, a dilation into a finite-dimensional target has dimension at least dim H + Σᵢ rk(I − FᵢFᵢ*) (paragraph after Corollary 2).
- Theorem 3: a jointly strongly continuous contraction family on a Banach space with T(t, t) = I has a dilation by translations on BUC(ℝ², X) through the difference map d(t, s) = a(t) − a(s), a(t) = (t, t²), and the nearest-point projection onto its image (Section 3).
- Theorem 3, algebra clause: for positive unital maps on a unital C*-algebra the same construction gives a unital C*-algebra, positive unital r, a unital *-homomorphism j and *-automorphisms U(t, s), and preserves commutativity (Section 3).
- The extension of Theorem 3 to a compact metrizable vertex space with a closed edge set containing the diagonal, through coordinates in the compact group 𝕋^ℕ (Section 3, paragraph after Theorem 3).
- A fixed mixed environment state can be purified by adding an environment factor and extending the unitary evolution by identity (Section 4, first paragraph).
- The maps 𝓛_A are completely positive and trace preserving, satisfy 𝓛_A𝓛_B = 𝓛_{AB}, and strong convergence of contractions gives pointwise trace-norm convergence (Section 4.1).
- Theorem 4: the channel family 𝓛_{T(t,s)} has a continuous dilation in the fixed-environment model exactly when T satisfies the adjoint-slice condition (Section 4.1).
- The counterexample of Section 2 gives a divisible, jointly pointwise trace-norm continuous family of channels without such a dilation (paragraph after Theorem 4).
- Theorem 5, first part: on a compact interval, a family of unitary channels Ad(A(t, s)) with a continuous dilation in the fixed-environment model is divisible (Section 4.2).
- Theorem 5, second part: A(t, s) = exp(i[(t − s)X + (t² − s²)Z/2]) on 0 ≤ s ≤ t ≤ 1 is smooth, has additive generators with geometric-growth witness ℓ(t, s) = 2√2(t − s), and is indivisible (Section 4.2).
- Each 𝓛_A preserves finite rank; for the Section 2 witness, s ↦ 𝓛_{T(b,s)} is continuous in pointwise trace norm while ‖(Φ_s*(B) − Φ_0*(B))e‖ = 1 for 0 < s ≤ b, so no strongly continuous choice of unitary lifts with one fixed environment state exists (Section 4.3, second paragraph).
- On ℂ^d the positive square root of the Choi matrix gives a norm-continuous choice of individual unitary lifts through the block completion of Theorem 1 (Section 4.3, last paragraph).
