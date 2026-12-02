# An exact rank-one approximation gap for a two-letter word Hankel operator

The project verifies Theorem 1 of the accompanying note, the singular numbers of
its operator, the comparison of the one-state error with the second singular
number, and the projection example. The operators act on the
full real square-summable word space, including the empty word. The norm is the
operator norm and the rank bound concerns the full operator range.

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
precompiled Mathlib files. The entry point is `WordHankelGap.lean`; it imports
`WordHankelGap/Basic.lean`, `WordHankelGap/Singular.lean`,
`WordHankelGap/Automaton.lean` and `WordHankelGap/Projection.lean`.

| Declaration in `WordHankelGap` | Verified statement |
|---|---|
| `hankel_coefficients` | Every row and column of the bounded example follows the specified concatenation convention. |
| `coefficients_commute` | Rank at most one forces the same series coefficient for either order of concatenating two words. |
| `structured_lower`, `vacuum_error` | The full word Hankel lower bound is √2 and the vacuum approximation attains it. |
| `unrestricted_lower`, `spectralApprox_error` | The unrestricted lower bound is 1 and the displayed bounded rank-one approximation attains it. |
| `structured_optimum`, `unrestricted_optimum`, `gap_strict` | Both values are attained minima in their stated classes, with a strict gap. |
| `hankel_basis_nil`, `hankel_antisymmetric`, `block_orthonormal` | Paragraph "Singular numbers": on the orthonormal pair e_ε, (e_ab − e_ba)/√2 the operator acts by the symmetric block with rows (1, √2) and (√2, 0). |
| `hankel_block_eigen_two`, `hankel_block_eigen_neg_one` | The block has eigenvalues 2 and −1, with eigenvectors √2·e_ε + (e_ab − e_ba)/√2 and e_ε − √2·(e_ab − e_ba)/√2. |
| `hankel_symmetric_kernel`, `hankel_basis_a`, `hankel_basis_b` | e_ab + e_ba is in the kernel; the operator sends e_a to −e_b and e_b to e_a on the one-letter plane. |
| `singularNumber`, `topVector_eq`, `negVector_eq`, `hankel_svd`, `norm_topVector`, `norm_negVector`, `rightSingular_orthonormal`, `leftSingular_orthonormal`, `singularNumber_pos` | Singular value decomposition H x = Σ σᵢ ⟨uᵢ, x⟩ vᵢ with orthonormal families uᵢ, vᵢ and positive singular numbers σ = (2, 1, 1, 1). |
| `adjoint_hankel`, `adjoint_hankel_comp` | The adjoint is the transpose, and H*H = Σ σᵢ² ⟨uᵢ, ·⟩ uᵢ: eigenvalues 4, 1, 1, 1 on the right singular vectors and zero on their orthogonal complement. |
| `oneStateSeries`, `oneStateSeries_vacuum` | Paragraph "Approximate minimization": δ_ε is the series of the one-state automaton with unit initial and final weights and zero transitions. |
| `oneState_rank`, `oneState_optimum`, `oneState_error_gt_second_singular` | Every bounded word Hankel operator of a one-state series has rank at most one; the exact one-state error is the attained minimum √2, which exceeds the second singular number 1. |
| `positiveProj`, `positiveProj_apply`, `positiveProj_eq_self_iff`, `positiveProj_idem`, `positiveProj_symm`, `positiveProj_comp_apply` | The orthogonal projection onto F²₀ fixes exactly the vectors with zero empty-word coordinate; composing with it deletes the row indexed by ε. |
| `norm_vacuum`, `positiveProj_comp_vacuum` | H_{δ_ε} has norm one and the projection sends it to zero. |

The Lean proof of the unrestricted minimum uses an
isometric two-dimensional subspace and an explicit attaining operator.

The singular numbers are indexed from zero in Lean, so `singularNumber 1` is the
second singular number. A one-state automaton is modelled by its initial weight,
final weight and one transition weight per letter.

## Outside the Lean project

### Cited from the literature
- A series whose Hankel matrix has finite rank is realized by a real weighted finite automaton (Lacroce, Panangaden and Rabusseau, Section 2.1) (paragraph "Approximate minimization").

### Reading of the source
- The coefficient convention (H_g e_v)_u = g(uv) is the row-word-first convention of Lacroce, Panangaden and Rabusseau, Theorem 8, equation (28) (first paragraph).
- The order dependence of the ab and ba coefficients was noted by Lacroce, Balle, Panangaden and Rabusseau, Section 3.1; in their one-letter setting, Section 4.4, the structured and unrestricted errors agree (paragraph "Approximate minimization").
- The full word matrix of Lacroce, Panangaden and Rabusseau, Theorem 8, and the operator with positive-degree target F²₀ of their Theorem 9 have different approximation geometries (last paragraph before "Lean verification").

### Scope
- Theorem 1 concerns the full word Hankel norm (last paragraph before "Lean verification").
