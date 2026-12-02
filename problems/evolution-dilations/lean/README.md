# Approximate invertible dilations of contractive Hilbert evolution families

SOTA PROJECT

This Lean project accompanies the note on the contractive Hilbert-space case of
Question 6.2 of van Neerven and Veraar.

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
precompiled Mathlib files. The entry point is `EvolutionDilation.lean`.

## Correspondence with the note

| Result | Declaration in namespace `EvolutionDilation` |
| --- | --- |
| Theorem 1. Uniform strong approximation through one Hilbert space | `exists_approximate_invertible_dilation` |
| Proposition 2. Exact factorization through continuous paths | `exists_path_factorization` |
| Theorem 3. Contractive evolution with no exact reflexive factorization | `witness_isEvolutionFamily`, `witness_isContractiveOn`, `witness_no_reflexive_factorization` |
| Proof of Theorem 1. Positivity of the reflected kernel, the isometric features `J(s)` and the forward partition of unity | `chronologicalGram_posSemidef`, `exists_continuous_features`, `exists_forward_partition` |
| Proof of Theorem 3. Translation and projection identities, cocycle law, contractivity, joint strong continuity and the reflexive obstruction | `transL_add`, `transL_continuous`, `QL_incoming`, `QL_outgoing`, `QL_vanish`, `IncomingData.T_comp`, `IncomingData.T_norm_le`, `IncomingData.T_sot`, `IncomingData.no_reflexive_factorization` |

The first theorem states uniform convergence using an eventual error bound on
all pairs of times. The second theorem uses the supremum norm on continuous maps
and is proved for normed spaces. The third theorem encodes reflexivity as
surjectivity of the canonical map to the bidual.

## Outside the Lean project

### Reading of the source
- The note treats the contractive Hilbert-space case of Question 6.2 of van Neerven and Veraar; an approximate invertible dilation is as in their Definition 4.6, Example 4.9 obtains one from commuting frozen semigroups and their adjoints, and since both factor norms are bounded by one, the dilation hypothesis of their Theorem 4.10 applies (first paragraph after the abstract).
- The positivity recursion is compared with the time-varying discrete dilation of Alpay, Ball and Peretz, Section 4 (proof of Theorem 1).
