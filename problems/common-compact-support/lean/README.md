# Common compact support for local operator moments

This project verifies the scalar-support theorem in the accompanying note.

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
precompiled Mathlib files. The entry point is `CommonMomentSupport.lean`.

| Declaration in `CommonMomentSupport` | Statement |
|---|---|
| `uniform_even_bound_of_nonmeagre` | Local exponential bounds on a nonmeagre set imply a uniform quadratic bound. |
| `support_subset_of_even_moment_bound` | An exponential even-moment bound implies support in the closed interval. |
| `common_support_of_nonmeagre` | Theorem 1, in the real part of the diagonal pairing. The same family of measures has common support. |
| `representsScalarMoments_iff_complex` | For a self-adjoint sequence the real-part equality is equivalent to the original complex equality. |
| `exists_common_compact_interval` | The all-vector case with the original self-adjoint and complex moment hypotheses. |
| `common_support_of_nonmeagre_complex` | The nonmeagre-set theorem directly with complex diagonal moments and self-adjointness. |
| `all_representing_measures_supported` | The same radius covers every finite scalar representing measure of every vector. |

## Outside the Lean project

### Cited from the literature

- Theorem 3.3 of Curto, Ech-charyfy, El Azhar and Zerouali: in a separable Hilbert space, the local operator moment condition on a compact set K gives a positive operator-valued Borel measure supported on K representing the sequence. Corollary 2 applies it to the common interval [−R, R] supplied by `exists_common_compact_interval` and `common_support_of_nonmeagre_complex` (proof of Corollary 2).

### Reading of the source

- In Remark 3.4(3), Curto et al. deduce existence of an operator-valued representing measure from determinacy when every vector admits a compactly supported measure, and ask whether the operator-valued measure itself can be taken to have compact support (paragraph before Corollary 2).
- The scalar tail estimate is the one in the proof of their Proposition 3.1 (proof of Theorem 1).
- The common bound supp μ_x ⊆ [−R, R] for all x is the local operator moment condition on K = [−R, R] in the hypothesis of their Theorem 3.3 (proof of Corollary 2).
