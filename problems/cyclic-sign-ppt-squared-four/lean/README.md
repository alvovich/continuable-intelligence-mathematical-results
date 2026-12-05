# PPT squared for cyclic sign covariance in dimension four

This Lean project accompanies the note "PPT squared for cyclic sign covariance in dimension four" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CyclicSignPPT.lean`. The main theorem is `CyclicSignPPT.main`, of type
`CyclicSignPPT.Statement`; the definitions and the statement are in `CyclicSignPPT/Statement.lean`.

## Formal scope

This settles the case of dimension four of the sentence of arXiv:2501.04786v2, Section VII, on the
PPT squared conjecture for channels with cyclic sign covariance.

`Statement` says: for all linear maps `Φ, Ψ` of the complex `4 × 4` matrices that are covariant
for the cyclic sign group (`Φ (U X Uᵀ) = U (Φ X) Uᵀ` for the signed cyclic permutations `U`) and PPT
(the Choi matrix and its partial transpose are positive semidefinite), the Choi matrix of `Φ ∘ Ψ`
is a finite sum of projections on product vectors. Trace preservation is not assumed.
`Sanity.lean`: the matrices `U` are orthogonal; `X ↦ tr X · 1` is covariant and PPT; the identity
is covariant and not PPT, and `id ∘ id` is not entanglement breaking. `Witness.lean`: a covariant
PPT map that is not entanglement breaking, so the theorem is about compositions only.

What the kernel evaluates (`decide +kernel`, no `native_decide`): `sum_signs` (the sum over the
`16` sign vectors of `ℤ/4` of a product of four signs) and `signs_pair` (four indices whose signs
agree for every sign vector are paired); both are statements about the fixed group `CDO(4)`. No
family that grows with a parameter is evaluated.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CyclicSignPPT.main`, `CyclicSignPPT.Statement` |
| Section 2, structure of covariant maps | `CyclicSignPPT.choi_eq`, `CyclicSignPPT.ent_covariant`, `CyclicSignPPT.ent_shift`, `CyclicSignPPT.ent_eq_zero`, `CyclicSignPPT.signs_pair`, `CyclicSignPPT.choi_invariant`, `CyclicSignPPT.rowA`, `CyclicSignPPT.rowB`, `CyclicSignPPT.rowC` |
| Section 2, PPT inequalities, `data` | `CyclicSignPPT.ppt_row`, `CyclicSignPPT.PptRow`, `CyclicSignPPT.psd_circulant`, `CyclicSignPPT.psd_minor`, `CyclicSignPPT.Circ.sq_le` |
| Section 2, formula of the composition | `CyclicSignPPT.covariant_comp`, `CyclicSignPPT.ent_comp`, `CyclicSignPPT.rowA_comp`, `CyclicSignPPT.rowB_comp`, `CyclicSignPPT.rowC_comp` |
| `lem:bounds` (b) | `CyclicSignPPT.adm_of_circ`, `CyclicSignPPT.Adm`, `CyclicSignPPT.Circ.mul`, `CyclicSignPPT.bilin_le`, `CyclicSignPPT.bilin_small` |
| `lem:bounds` (a) | `CyclicSignPPT.offdiag`, `CyclicSignPPT.piece`, `CyclicSignPPT.two_pieces`, `CyclicSignPPT.add_mul_ge` |
| `lem:bounds` (c) | `CyclicSignPPT.excess_le` |
| `prop:choice` | `CyclicSignPPT.exists_choice`, `CyclicSignPPT.case_half`, `CyclicSignPPT.case_disc`, `CyclicSignPPT.disc_le`, `CyclicSignPPT.disc_aux`, `CyclicSignPPT.case_large`, `CyclicSignPPT.case_small`, `CyclicSignPPT.cap_sq` |
| Section 3, separable triples, twirl | `CyclicSignPPT.Sep`, `CyclicSignPPT.sep_twirl`, `CyclicSignPPT.twirl`, `CyclicSignPPT.sum_signs`, `CyclicSignPPT.tri`, `CyclicSignPPT.SepT` |
| `lem:pieces` (a) | `CyclicSignPPT.sepT_diag` |
| `lem:pieces` (b) | `CyclicSignPPT.sepT_edge_unit`, `CyclicSignPPT.sepT_edge`, `CyclicSignPPT.exists_mean`, `CyclicSignPPT.exists_pair` |
| `lem:pieces` (c) | `CyclicSignPPT.sepT_diameter_unit`, `CyclicSignPPT.sepT_diameter` |
| `lem:pieces` (d) | `CyclicSignPPT.sepT_phase_unit`, `CyclicSignPPT.mix_b`, `CyclicSignPPT.sepT_phase`, `CyclicSignPPT.exists_modulus` |
| Section 4, the cases `E ≤ 0` and `E > 0`, `conds` | `CyclicSignPPT.sepT_reduce`, `CyclicSignPPT.sepT_small`, `CyclicSignPPT.exists_clamp_complex`, `CyclicSignPPT.core_one`, `CyclicSignPPT.core` |
| definitions checked | `CyclicSignPPT.signedShift_mul_transpose`, `CyclicSignPPT.traceMap_covariant`, `CyclicSignPPT.traceMap_ppt`, `CyclicSignPPT.id_not_ppt`, `CyclicSignPPT.id_not_eb`, `CyclicSignPPT.main_witness` |
| `prop:witness` | `CyclicSignPPT.witnessMap`, `CyclicSignPPT.witnessMap_covariant`, `CyclicSignPPT.witness_ppt`, `CyclicSignPPT.witness_not_breaking` |

## Outside the Lean project

### Cited from the literature
* The remark on the question: the sentence of arXiv:2501.04786v2, Section VII, and its Definition IV.1; Conjecture 5.1
  of arXiv:2011.03809 and its theorem for the diagonal unitary covariant maps; the theorem of Nechita and Park
  (arXiv:2403.03667v2); the conjecture for all maps in `d ≤ 3` (arXiv:1807.01266, arXiv:1807.03636); the
  sentence and the sufficient condition of arXiv:2609.32979v1.
* The numerical evidence of arXiv:2011.03809 on factor width greater than two (named in this README; the note does not
  quote it).

### Reading of the source
* Novelty: the result was not found by the recorded search of 24 November 2026, and no wider claim of novelty is
  made.

### Scope
* The theorem makes no statement against the numerical evidence of arXiv:2011.03809 on factor width greater than two.
* The PPT squared conjecture for all maps in `d = 4`, and for all DOC maps in `d = 4` (Conjecture 5.1 of
  arXiv:2011.03809 at `d = 4` is larger: `A, B, C` need not be circulant), is the next question.
* The key open problem of arXiv:2501.04786v2, Section VII (the cone of circulant TCP vectors, criteria for
  membership), in full and in part, is a further question.
* The cyclic sign case for `d ≥ 5` is the next question.
* The theorem is not derived from the unrestricted conjecture (false in dimension `10`) and makes no statement about
  it.
* The theorem is about compositions: a single PPT map of the class need not be entanglement breaking
  (`prop:witness`, `Witness.lean`).
* The theorem is on linear maps and contains channels.

### Argued in the note
* That the cyclic sign case `d ≤ 3` is known and not new: it is contained in the conjecture for all maps in `d ≤ 3`, proved
  in arXiv:1807.01266 and arXiv:1807.03636 (remark on the question).
* The remark at the end of Section 4: the proof gives a decomposition into products of vectors supported on at most two
  indices and of vectors of the form `(1, t, 1, t)` with phases.
