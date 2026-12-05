# Exact T-count and T-depth of layered products of Pauli rotations

This Lean project accompanies the note "Exact T-count and T-depth of layered products of Pauli
rotations" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `PauliLayers.lean`. The main theorems are `PauliLayers.main`, of type
`PauliLayers.Statement`, and `PauliLayers.main_criterion`, of type `PauliLayers.StatementCriterion`; the
definitions and the statements are in `PauliLayers/Statement.lean`.

## Formal scope

No source read asks this question; the formulation is ours. `Statement` gives the exact
T-count of a product of Pauli rotations written in linked layers (in the written or in the reversed
order), and the exact T-depth if there are more rotations than fit into one layer less.
`StatementCriterion` gives, for an arbitrary word of `N ≥ 1` rotations, the exact condition under which the
denominator exponent is smaller than `N`, and the T-count `N` in the other case; it is the iteration of
the proved half of Lemma 8(b) of arXiv:2608.22801v1 with the known lower bound.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `PauliLayers.main`, `PauliLayers.full_layers` |
| `cor:chain` | `PauliLayers.tCount_chain`, `PauliLayers.tCount_periodic` |
| `prop:xz` | `PauliLayers.two_full_layers`, `PauliLayers.isLayered_xz` |
| `thm:criterion` | `PauliLayers.main_criterion` |
| `lem:rotation` | `PauliLayers.conj_rot_comm`, `PauliLayers.conj_rot_anti` |
| `lem:lattice` | `PauliLayers.vec_injective`, `PauliLayers.not_mem_lat`, `PauliLayers.conj_rot_step`, `PauliLayers.clifford_lat`, `PauliLayers.tCircuit_lat`, `PauliLayers.tCircuit_lat'`, `PauliLayers.denominatorLE_iff` |
| `lem:point` | `PauliLayers.run_layer_point`, `PauliLayers.inv_run` |
| `lem:pairing` | `PauliLayers.exists_pairing` |
| `prop:growth` | `PauliLayers.run_layered_ne_zero` |
| `lem:clifford` | `PauliLayers.quarter_isClifford`, `PauliLayers.rot_neg_eq`, `PauliLayers.swapC_isClifford`, `PauliLayers.swapC_apply`, `PauliLayers.swapC_fix` |
| `prop:diag` | `PauliLayers.exists_diagonalizer`, `PauliLayers.layer_eq` |
| Section 1, Pauli operators | `PauliLayers.pauli`, `PauliLayers.symp`, `PauliLayers.pauli_mul`, `PauliLayers.pauli_comm`, `PauliLayers.pauli_anticomm`, `PauliLayers.pauli_conjTranspose`, `PauliLayers.pauli_mul_self` |
| Section 1, circuits, layers, words | `PauliLayers.rot`, `PauliLayers.IsClifford`, `PauliLayers.isClifford_smul`, `PauliLayers.isClifford_one`, `PauliLayers.TCircuit`, `PauliLayers.TDepthCircuit`, `PauliLayers.IsLayer`, `PauliLayers.Linked`, `PauliLayers.IsLayered`, `PauliLayers.wordUnitary`, `PauliLayers.step`, `PauliLayers.run`, `PauliLayers.DenominatorLE` |
| Section 1, the linking condition cannot be dropped | `PauliLayers.rot_mul_rot_neg` |
| Section 2, proof of `thm:main` | `PauliLayers.le_of_tCircuit`, `PauliLayers.tCircuit_of_depth`, `PauliLayers.conjTranspose_prod_rot` |
| Section 3, circuits of a word | `PauliLayers.tCircuit_word`, `PauliLayers.tDepthCircuit_word` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark on sources (Section 1): the channel representation, the exponent and the
  T-count of Gosset, Kliuchnikov, Mosca and Russo and their Theorem 1; the bounds T-count ≥ exponent and
  T-depth ≥ T-count/`n` (Gheorghiu, Mosca and Mukhopadhyay, Section 5 and Fact 3.2; Corollary 2 of Kam et al.);
  Lemmas 7 and 8 and Sections VII and IX of Kam et al.; Lemma 2.4, Proposition 2.2 and Theorem 4.2 of
  Kliuchnikov; the stabilizer-nullity bound of Jiang and Wang (Theorems 7 and 11); the exact T-counts of CCZ
  layers of Mazumder.
* Gottesman, arXiv:quant-ph/9807006v1, Section 3: "R, P, and CNOT, applied to arbitrary qubits or pairs of qubits,
  generate the full Clifford group C", with R the Hadamard matrix, P = diag(1, i) and C the normalizer of the Pauli
  group; the note does not use it.

### Reading of the source
* The readings in the remark on sources: that `R(P)` of Gosset et al. is `e^{iπ/8} exp(-iπ P/8)`; that
  Corollary 2 for `n = 1` is the induction in the proof of their Theorem 1, since for one qubit neighbours that
  differ anticommute; that Theorem 4 is the iteration of the proved half of Lemma 8 of Kam et al. with the
  known lower bound; that Theorem 1(a) for one layer is Lemma 2.4 of Kliuchnikov; and that no statement of Theorem 1
  for `n ≥ 2` and at least two nonempty layers was found in the sources read (search of 24 November 2026).
* In the same remark: Gottesman leaves global phases implicit in his Section 3.

### Scope
* Words whose layers are dependent, words that are linked in neither direction, the T-depth when
  `N ≤ n(r - 1)`, and circuits with ancillas are the next questions (remark on scope, Section 1).
* A closed characterization of the T-count for `n ≥ 2` (Section IX of Kam et al.) is the next question.

### Argued in the note
* In the remark on sources (Section 1): a gate `T*` is `T` times a Clifford unitary, so it counts as one gate
  `T`.
* In the remark on sources (Section 1): the T-count `2n` of Proposition 3 also follows from the stabilizer-nullity
  bound of Jiang and Wang, whose value for this product is two per qubit, and that bound is at most `2n`.
* In the same remark: with the global phases, the group generated by R, P and CNOT in Gottesman's sentence is the
  group of Clifford unitaries of Section 1; the proofs do not use this.
