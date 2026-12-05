# Exact stabilizer rank of two, three and four copies of the T state

This Lean project accompanies the note "Exact stabilizer rank of two, three and four copies of the
T state" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `StabRankGalois.lean`. The main theorem is `StabRankGalois.main`, of type
`StabRankGalois.Statement`; the definitions and the statement are in
`StabRankGalois/Statement.lean`.

## Formal scope

Vectors of `m` qubits are functions `(Fin m → ZMod 2) → ℂ`. A stabilizer state is a nonzero common
eigenvector of the Pauli operators `Z^v X^u` with `(u, v)` in an `m`-dimensional subspace of
`𝔽₂^m × 𝔽₂^m`; normalization is irrelevant. `stabRank ψ` is the least number of stabilizer states
with `ψ` in their complex span. `magic m` is the `m`-th tensor power of `|0⟩ + e^{iπ/4} |1⟩`.
`Statement` says that `stabRank (magic m) = m` for `m = 2, 3, 4`.

The state is the edge (H-type) orbit of the stabilizer octahedron, called T in arXiv:2106.07740 and H
in arXiv:1506.01396, 2106.03214 and 2605.28586. It is not the face state, called T in 2605.28586, whose
stabilizer rank at four copies is three.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `StabRankGalois.main` |
| `prop:class` | `StabRankGalois.isStabilizer_explicit`, `StabRankGalois.CliffordOrbit.isStabilizer`, `StabRankGalois.exists_isCombination`, `StabRankGalois.stabRank_eq_one`, `StabRankGalois.not_isStabilizer_magic_one` |
| `lem:good` | `StabRankGalois.IsStabilizer.good`, `StabRankGalois.Good.edge`, `StabRankGalois.Good.normalize` |
| `lem:descent` | `StabRankGalois.ζ_notMem`, `StabRankGalois.sq_ne_I`, `StabRankGalois.descent`, `StabRankGalois.exists_parts` |
| `prop:three` | `StabRankGalois.two_le`, `StabRankGalois.not_good_three`, `StabRankGalois.three_le` |
| `lem:plane` | `StabRankGalois.plane_ev`, `StabRankGalois.plane_od` |
| `lem:ones` | `StabRankGalois.w4_mem` |
| `lem:char` | `StabRankGalois.eps_not_affine`, `StabRankGalois.del_not_affine` |
| `lem:summand` | `StabRankGalois.summand` |
| `prop:nottwo` | `StabRankGalois.not_two` |
| `prop:four` | `StabRankGalois.four_le` |
| `prop:upper` | `StabRankGalois.isCombination_two`, `StabRankGalois.isCombination_three`, `StabRankGalois.isCombination_four` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the definitions | `StabRankGalois.pauli`, `StabRankGalois.IsStabilizer`, `StabRankGalois.IsCombination`, `StabRankGalois.stabRank`, `StabRankGalois.magic`, `StabRankGalois.magic_eq_pow` |
| Section 1, gates | `StabRankGalois.basisState`, `StabRankGalois.hadamard`, `StabRankGalois.phaseGate`, `StabRankGalois.cnot`, `StabRankGalois.CliffordOrbit`, `StabRankGalois.IsStabilizer.hadamard`, `StabRankGalois.IsStabilizer.phaseGate`, `StabRankGalois.IsStabilizer.cnot` |
| Section 1, the phase of the explicit form | `StabRankGalois.phase`, `StabRankGalois.phase_add` |
| Section 2, good vectors | `StabRankGalois.Good`, `StabRankGalois.good_zero`, `StabRankGalois.Good.smul` |
| Section 2, the field `K` and the parts | `StabRankGalois.Qi`, `StabRankGalois.ev`, `StabRankGalois.od`, `StabRankGalois.magic_eq` |
| Section 4, translation by the all-ones string | `StabRankGalois.eps`, `StabRankGalois.del`, `StabRankGalois.ev_add_w4`, `StabRankGalois.od_add_w4` |

Not used in the note: `StabRankGalois.isCombination_stabRank` (the infimum is attained),
`StabRankGalois.isStabilizer_basisState`, `StabRankGalois.isStabilizer_plus`,
`StabRankGalois.isStabilizer_plus_I` and `StabRankGalois.isStabilizer_bell` (examples).

Not claimed in Lean:

* that every vector with `IsStabilizer` is of the explicit form or in the Clifford orbit of a basis
  state (the converse directions are proved);
* the remarks of the note; in particular that the stabilizer rank of copies of `H` is the one of
  copies of `T`;
* any value or bound for five or more copies;
* any statement about the literature. The values were known before: they are the rows `n = 2, 3, 4` of a
  conjecture of Bravyi, Smith and Smolin (arXiv:1506.01396v1). The value at `m = 2` is elementary; at
  `m = 3, 4` the decompositions come from a numerical search (Bravyi, Smith, Smolin) and the lower bounds
  from enumeration of stabilizer states (the stabrank repository; for `m = 4` also arXiv:2605.28586v1);
* that the proof does not enumerate. The proof here does not list stabilizer states, but this is a
  property of the proof and not a part of `Statement`.

The descent step (`StabRankGalois.descent`) is stated, for another scaling of the state, in
`verify_challenge/cert_qubit_galois_m3_m4.py` of the stabrank repository
(https://github.com/unitaryfoundation/stabrank, commit 25b0c8d8), together with the reductions made from it in
`StabRankGalois.three_le` and `StabRankGalois.four_le` (vectors in the plane of the two parts; three vectors
pairwise parallel modulo it). No code was taken.
