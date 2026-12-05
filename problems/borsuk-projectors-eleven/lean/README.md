# The projector set of four-dimensional space is covered by eleven sets of smaller diameter

This Lean project accompanies the note of the same title by SOTA PROJECT. The set and the undetermined value are from
OpenAI, *A nine-dimensional counterexample to Borsuk's covering assertion* (23 September 2026), Section 1; the
definitions of the projectors and of the set are taken from its comparator file `BorsukNine.lean` (repository
openai/math, commit f5702854, Apache License 2.0), and the
shape of the cover condition follows it.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `BorsukEleven.lean`.

| Module | Content |
| --- | --- |
| `BorsukEleven.Statement` | projectors, the projector set, covers by sets of smaller diameter, the statement |
| `BorsukEleven.Main` | distances, the three inequalities, the eleven cells, the theorem |
| `BorsukEleven.Sanity` | projectors are symmetric idempotents of trace one, the diameter is attained at orthogonal lines, covers may be padded |

## Formal scope

`BorsukEleven.main` proves `Statement`: `Metric.diam projectorSet = √2` and `HasSmallCover projectorSet 11`, where
`HasSmallCover Y m` means that `m` subsets of `Y`, each of diameter strictly smaller than `Y`, cover `Y`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BorsukEleven.main` |
| `lem:dist` | `BorsukEleven.dist_projector_sq`, `BorsukEleven.diam_projectorSet`, `BorsukEleven.dist_eq_sqrt_two_iff` |
| `lem:compact` | `BorsukEleven.diam_image_lt` |
| `lem:cover` | `BorsukEleven.exists_mem`, `BorsukEleven.exists_mem_of_nonneg` |
| `lem:polar` | `BorsukEleven.polar_pos` |
| `lem:side` | `BorsukEleven.side_pos` |
| `lem:corner` | `BorsukEleven.corner_pos` |
| `prop:cells` | `BorsukEleven.inner_pos_of_mem` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, projectors, the set, covers | `BorsukEleven.projector`, `BorsukEleven.projectorSet`, `BorsukEleven.HasSmallCover` |
| Section 1, the least number | `BorsukEleven.borsukNumber_le`, `BorsukEleven.HasSmallCover.succ` |
| Section 2, the cells, their number and compactness | `BorsukEleven.cellSet`, `BorsukEleven.card_cell`, `BorsukEleven.isCompact_cellSet`, `BorsukEleven.norm_of_mem`, `BorsukEleven.projector_neg` |

## Outside the Lean project

### Cited from the literature
* The lower bound: ten sets of smaller diameter do not cover the projector set (Theorem 1.1 of the OpenAI paper of
  23 September 2026, read). The authors accompany it with their own Lean formalization (openai/math,
  `lean/OAI/Geometry/Borsuk`, commit f5702854); of it only the statement file `BorsukNine.lean` was read (no proof),
  and it is not built, run or imported here.
* The remark on the source: Theorem 1.1 of the OpenAI paper and its sentence on the exact value of `b(X)`.
* The remark on numerical predecessors: the numerical covers by eleven sets in two public repositories (9 and
  10 October 2026), with their own sentences that the covers are numerical and not certified.
* The remark on an earlier certificate: the day entry 505 of erdosproblemaday.com (closed 20 October 2026) with an exact
  rational vertex enumeration giving eleven pieces for the same set, and its SAT check of the finite obstruction of
  Theorem 1.1 (verification bundle pw/erdosproblemaday-verification, commit fc14c82).
* The remark of the last section: the 63-dimensional finite counterexample of Grinsztajn (cited, not read; as reported in
  the OpenAI paper); the comment of G. Damásdi of 21 October 2026 on G. Kalai's blog post of that day (read): his report
  that ChatGPT showed every finite subset of the projector set to be 8-colourable, and his argument (the sixteen regions
  of the three-sphere cut out by the coordinate hyperplanes, opposite regions coloured alike with eight colours, the
  hyperplanes chosen to avoid the finite set); and Walkup's bound on triangulations of the real projective three-space
  (cited, not read; as quoted by the OpenAI paper).

### Argued in the note
* The value `b(X) = 11` (Section 1, the remark on the value of `b(X)` after Theorem 1): Theorem 1 (`BorsukEleven.main`)
  together with the lower bound `b(X) >= 11` of Theorem 1.1 of the OpenAI paper (read, not checked in Lean); the
  combination is the note's.
* The remark of the last section: that every finite subset of the projector set is covered by eight sets of diameter
  less than `√2`, from the 8-colouring reported by G. Damásdi, since a finite subset of the projector set has diameter
  less than `√2` exactly when it has no two orthogonal lines (Lemma 2).

### Reading of the source
* The remark on numerical predecessors: that neither repository gives a proof, and that the cells of the note are not
  taken from there.
