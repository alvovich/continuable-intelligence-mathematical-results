# Exact fixed-signal dimension in Example 19

This Lean project verifies the results of the accompanying note on Example 19 of
Hossain and Trenn, *Reduced realization for switched linear systems with known
mode sequence*, Automatica 154 (2023), 111065.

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
precompiled Mathlib files. The entry point is `SwitchedRealization.lean`.

| Declaration in SwitchedRealization | Statement |
|---|---|
| `original_pieces`, `original_switch_values`, `original_piece_continuity` | Explicit original output, the value of the jump, and continuity up to each dwell endpoint. |
| `reduced_pieces`, `scalar_pieces` | The explicit realizations reproduce all three output pieces, including endpoint continuations. |
| `minimum_nonzero`, `minimum_zero` | Theorem 1. Matching the zero-state output on the fixed half-open signal interval requires at least the stated dimension in each mode. The constructed realizations attain those bounds. |
| `reach₀_eq`, `reach₁_eq`, `reach₂_eq`, `unobs₀_eq`, `unobs₁_eq`, `unobs₂_eq`, `algorithm_profile` | Theorem 2. Computation of the spaces in (11)–(12) and the retained block dimensions of Lemma 5. |
| `smaller_than_algorithm` | For every fixed signal, the explicit realization has smaller total dimension than the algorithmic realization. |
| `middle_lower_bound`, `positive_profile`, `reduced_realizes`, `scalar_realizes` | Proof of Theorem 1. The cut at an interior time of the middle dwell gives a linear map onto the plane when cos τ ≠ 0; every mode dimension is at least one; the two explicit systems realize the map. |

The model uses the variation-of-constants formula (6) for arbitrary constant
matrices and integrable inputs, and (7) for the right-hand output at a switch.

## Outside the Lean project

### Cited from the literature
- The retained block of Hossain and Trenn, Lemma 5, has dimension dim R̄_k − dim(R̄_k ∩ Ū_k); `algorithm_profile` uses this formula (proof of Theorem 2).

### Reading of the source
- The class of realizations is that of Hossain and Trenn, Definition 1 and Eqs. (6)–(7): integrable input, zero initial state, output of the entering mode at each switch, observation interval [t_0, t_f) (Section 1, first paragraph).
- Hossain and Trenn already observe the scalar realization at τ = π/2 (proof of Theorem 1).
- The algorithm is that of Hossain and Trenn, Eqs. (11)–(12) (Section 2).
- Example 19 of Hossain and Trenn lists a one-dimensional final unobservable space and the profile (1,3,2); the recursions give the full plane ker C_2 and (1,3,1). With Theorem 1 this refutes the conjecture in Section 6 of Hossain and Trenn for the class of Definition 1 (paragraph after Theorem 2).

### Scope
- The comparison allows choosing a realization for each fixed signal; a single realization for an interval of dwell values would impose a different constraint (paragraph after Theorem 2).
