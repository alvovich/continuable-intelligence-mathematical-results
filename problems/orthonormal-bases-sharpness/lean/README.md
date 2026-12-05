# When the spark bound for unions of orthonormal bases is sharp

This Lean project accompanies the note "When the spark bound for unions of orthonormal bases is sharp" by SOTA PROJECT. The
question is from R. Gribonval and M. Nielsen, Report R-2003-16 (Appl. Comput. Harmon. Anal. 22 (2007)), Section 6.3.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BasesSharp.lean`. The main theorem is `BasesSharp.main`, of type `BasesSharp.Statement`; the definitions and the
statement are in `BasesSharp/Statement.lean`.

## Formal scope

`union B` is the family of all vectors of the orthonormal bases `B l`, indexed by `Fin L × ι`. `IsSpark 𝕜 D z` says that `z` is the least
size of a linearly dependent finite subfamily, `IsCoherence 𝕜 D μ` that `μ` is the greatest modulus of the inner product of two columns
with different indices. `AttainsWith 𝕜 L μ` says that in some dimension some union of `L` orthonormal bases has coherence `μ` and spark `z`
with `μ z = 1 + 1 / (L - 1)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BasesSharp.main`, `BasesSharp.exists_real_blocks`, `BasesSharp.attainsWith_of_blocks`, `BasesSharp.exists_complex_basis` |
| `lem:uncertainty` | `BasesSharp.uncertainty` |
| `lem:squares` | `BasesSharp.blocks_inequality` |
| `prop:necessity` (a) | `BasesSharp.le_coherence_mul_card`, `BasesSharp.exists_blocks` |
| `prop:necessity` (b) | `BasesSharp.exists_of_attains`, `BasesSharp.spark_eq` |
| `lem:bases` | `BasesSharp.exists_no_root`, `BasesSharp.exists_real_char`, `BasesSharp.quad_eq_zero`, `BasesSharp.quad_add`, `BasesSharp.polar_eq_zero`, `BasesSharp.norm_esum`, `BasesSharp.exists_basis`, `BasesSharp.norm_inner_vec`, `BasesSharp.norm_inner_single` |
| `lem:refl` (a) | `BasesSharp.refl_eq`, `BasesSharp.refl_self`, `BasesSharp.abs_coeff_le` |
| `lem:refl` (b) | `BasesSharp.abs_inner_simplex_le`, `BasesSharp.abs_inner_refl_le` |
| `lem:blocks` | `BasesSharp.sum_bcoef_mul`, `BasesSharp.sum_bcoef`, `BasesSharp.sum_abs_bcoef` |
| `prop:stage` | `BasesSharp.Stage.step`, `BasesSharp.Stage.iterate` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: equality for `L = 2^r + 1` and `M = 2^{-rt}` in prescribed real dimensions by
  Shen, Yu, Shen and Li (Theorems I.1 and I.2), who mention the discussion of tightness by Gribonval and Nielsen, and by Zhang
  and Ge (Theorem 1.4); Problem 1 of Zhang and Ge; the relaxed minimum of Li and Zhong, in which equal block sizes occur.
* Our earlier work [SO] ("Unions of orthonormal bases with extremal spark"), proved in its own Lean project: the case `m = 1`,
  quoted in the remark of Section 1.

### Reading of the source
* The reading in Section 1 of the quoted sentence of Gribonval and Nielsen as the question for which `L` and `M` equality
  occurs, the dimension being free; and the remark of Section 1: the case `m = 1` answers their question whether equality can be
  approached, and the equal block sizes of Proposition 4 are those of the relaxed minimum of Li and Zhong.

### Scope
* Which dimensions occur for given `L` and coherence, and which dictionaries attain equality, are the next questions, stated in
  "Further questions".
