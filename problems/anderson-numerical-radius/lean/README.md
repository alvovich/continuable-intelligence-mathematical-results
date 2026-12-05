# Windowed Anderson acceleration of an affine map below the numerical radius

This Lean project accompanies the note of the same title by SOTA PROJECT. The question is from
G. Lerman and T. Zhang, *When Windowed Anderson Acceleration Converges Faster*, arXiv:2610.30073v1, concluding
remarks.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `AndersonCeiling.lean`.

| Module | Content |
| --- | --- |
| `AndersonCeiling.Statement` | runs of AA(m), numerical and spectral radius, the two statements |
| `AndersonCeiling.Fourier`, `AndersonCeiling.RealForm` | the numerical radius and finitely supported sequences |
| `AndersonCeiling.Energy` | the defects of a tail |
| `AndersonCeiling.Limit` | sequences without defect |
| `AndersonCeiling.Toeplitz` | the window matrix, convergent linear systems |
| `AndersonCeiling.Window` | the limit of windows, the energy of a tail |
| `AndersonCeiling.Run` | from a run to the rescaled sequence, decay |
| `AndersonCeiling.Main` | the two theorems |
| `AndersonCeiling.Extras` | the block form |
| `AndersonCeiling.Sanity` | the example of the source, existence of runs, AA(0) |

## Formal scope

`AndersonCeiling.main` proves `Statement` and `AndersonCeiling.main_ceiling` proves `StatementCeiling`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `AndersonCeiling.main` |
| `prop:example` | `AndersonCeiling.numericalRadius_exampleW`, `AndersonCeiling.spectralRadius_exampleW_le`, `AndersonCeiling.example_uniformlyBelow` |
| `thm:ceiling` | `AndersonCeiling.main_ceiling` |
| `thm:block` | `AndersonCeiling.block_form` |
| `lem:fourier` | `AndersonCeiling.norm_sum_inner_succ_le`, `AndersonCeiling.sum_transform` |
| `lem:contr` | `AndersonCeiling.contr_smul_realOp`, `AndersonCeiling.Contr` |
| `lem:run` | `AndersonCeiling.exists_rescaled_le`, `AndersonCeiling.exists_rescaled`, `AndersonCeiling.exists_mixed` |
| `lem:energy` | `AndersonCeiling.sum_defect_le`, `AndersonCeiling.defect` |
| `lem:norm` | `AndersonCeiling.norm_of_noDefect`, `AndersonCeiling.gram_step` |
| `lem:average` | `AndersonCeiling.average_eq` |
| `prop:band` | `AndersonCeiling.gram_band` |
| `lem:matrix` | `AndersonCeiling.windowMatrix_det_ne_zero`, `AndersonCeiling.toeplitz_injective` |
| `lem:linear` | `AndersonCeiling.tendsto_of_mulVec` |
| `prop:orbit` | `AndersonCeiling.exists_orbit_of_limit` |
| `prop:window` | `AndersonCeiling.exists_window_bound` |
| `prop:tail` | `AndersonCeiling.exists_tail_bound` |
| `lem:decay` | `AndersonCeiling.decay_of_tail` |
| `lem:spectral` | `AndersonCeiling.le_spectralRadius_of_orbit` |
| `lem:errors` | `AndersonCeiling.error_le` |
| `lem:subspace` | `AndersonCeiling.exists_subspace_of_orbit`, `AndersonCeiling.exists_run_of_subspace` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, runs, residuals, radii | `AndersonCeiling.IsRun`, `AndersonCeiling.residual`, `AndersonCeiling.numericalRadius`, `AndersonCeiling.spectralRadius`, `AndersonCeiling.UniformlyBelow` |
| Section 1, runs exist, AA(0) | `AndersonCeiling.exists_run`, `AndersonCeiling.isRun_zero` |
| Section 2, conditions (R) and (M), shifts, growth | `AndersonCeiling.Relations`, `AndersonCeiling.Member`, `AndersonCeiling.Relations.shift`, `AndersonCeiling.Member.shift`, `AndersonCeiling.Relations.norm_succ_le` |
| Section 3, equation (1) | `AndersonCeiling.inner_of_noDefect`, `AndersonCeiling.inner_defect` |
| Section 4, ceiling orbits, subsequences | `AndersonCeiling.IsCeilingOrbit`, `AndersonCeiling.exists_subseq` |
| Section 5, no orbit, factor, block | `AndersonCeiling.no_orbit_of_spectralRadius_lt`, `AndersonCeiling.uniformlyBelow_of_no_orbit`, `AndersonCeiling.block_of_no_orbit`, `AndersonCeiling.limsup_le_of_geometric` |
| Section 5, inner products on the subspace | `AndersonCeiling.inner_realOp_eq`, `AndersonCeiling.inner_pow_eq` |

## Outside the Lean project

### Cited from the literature
* The results of Lerman and Zhang quoted in the first remark of Section 1 (Theorems 5.1, 5.4, S3.7, S3.10, Proposition S3.8,
  Remark S3.13), the sentence of their introduction and the question of their concluding remarks.

### Reading of the source
* That "nonspectraloid" means `ρ(W) < w(W)` (first remark of Section 1).
* The attributions in the second remark of Section 1: the characterisation for normaloid matrices is contained in Theorem 4.1 of
  Lerman and Zhang; the window relations, the energy identity, the adjoint relation and the Gram band are taken from their proofs;
  Lemma 5, the passage to the rate and the block form, and the step from the failure of (iii) correspond to Theorems 5.1, 5.4 and
  S3.7; what is added is compactness in place of periodicity and the inverse of a fixed matrix.

### Scope
* Explicit constants, matrices with numerical radius at least one, and nonlinear maps are the next questions, stated in "Scope and
  further questions".

### Argued in the note
* The equivalence, by the spectral theorem for orthogonal maps, of condition (iii) of Theorem 3 with the existence of a probability
  measure on the phases of `w⁻¹ W|_V` with the cosine moments `w^j` (second remark of Section 1).
