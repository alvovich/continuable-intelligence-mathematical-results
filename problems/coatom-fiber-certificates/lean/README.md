# Sharp sizes of coatom-fiber certificates

This standalone Lean project accompanies the note by SOTA PROJECT on partial Frankl completeness.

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
precompiled Mathlib files. The entry point is `FranklCoatom.lean`; it imports
`FranklCoatom/VariableSizes.lean`, `FranklCoatom/Examples.lean` and
`FranklCoatom/Weighting.lean`.

## Statements

Import `FranklCoatom`. The names in the table lie in that namespace.

| Note | Lean declarations |
| --- | --- |
| Actual family, union closure and seed | `family`, `family_union_closed`, `seed_mem` |
| Exact traces and cardinality restriction | `trace_at_label`, `trace_empty_off_labels`, `admissible_of_block_size` |
| Exact family size and both frequency counts | `family_card`, `twice_core_frequency`, `tag_frequency`, `tag_abundant`, `strict_core_iff` |
| Theorem 1, prescribed-length incidence criterion and its attaining blocks | `prescribed_certificate_iff`, `prescribed_degree_iff`, `variableBlock`, `variableBlock_card`, `variableBlock_degree_le` |
| Theorem 1, least maximum incidence | `incidenceCeiling_attained`, `incidenceCeiling_minimal` |
| Corollary 2, exact minimum and three-tag boundary | `certificate_iff`, `minimumTags_attained`, `minimumTags_optimal`, `minimum_family_card`, `sharp_family`, `minimumTags_eq_three_iff` |
| Instances after Corollary 2: at (n, d) = (10, 2) three tags and three disjoint pairs give a certificate with 1035 members, three being the minimum; at (n, d) = (9, 4) the minimum is nine tags | `pairBlocks`, `pairBlocks_disjoint_card`, `pairBlocks_certificate`, `pairBlocks_family_card`, `minimumTags_ten_two`, `instance_ten_two`, `minimumTags_nine_four`, `instance_nine_four` |
| Section 3, reduction of the weighting test for the seed {∅, X}: for every V containing the seed, the test holds exactly when w(D) ≥ 1/2 for every nonempty D ∈ V | `weight`, `IsProbability`, `SeedStable`, `WeightingTest`, `weightingTest_iff`, `exists_weightingTest_iff` |
| Section 3, the cutoff 2d ≥ n for V_d: uniform weighting when 2d ≥ n; a cyclic interval of length d of weight below 1/2 when 2d < n | `classV`, `exists_light_interval`, `exists_half_weighting_classV_iff`, `classV_weightingTest_iff` |

The core is `Fin n`, the outside tag set is `Fin m`, and `family` is a
finite set of actual subsets of their disjoint union. `minimumTags n d`
uses the natural-number expression `2 * ((d - 1) / (n - 2*d) + 1) + 1`,
which equals the note's ceiling formula for `0 < d` and `2*d < n`.
The formal trace and strict-minority results cover the
explicit families in the note.
`WeightingTest V w` states the weighting test for the seed {∅, X} in the
form used in Section 3: the sum of w(S) − 1/2 over every seed-stable trace
of V (a nonempty union-closed family of members of V, closed under union
with ∅ and X) is nonnegative; `weight w S` is the sum of `w` over `S`.

## Outside the Lean project

### Cited from the literature

- Pulaj and Wood, Theorem 5.2: the weighting criterion for V-Frankl completeness of a seed (Section 3).

### Reading of the source

- Pulaj and Wood ask about the limits of V-Frankl completeness, Section 6 of their paper (first paragraph).
- The construction uses Poonen's coatom amplification (Poonen; Bruhn and Schaudt, Section 4); in the case of three singleton blocks, van der Hout and Roos give the corresponding 19-member example with an additional common outside tag, Figure 1 (second paragraph).
- The incidence bound is a special case of Gale's supply and demand theorem, Section 3 (Section 2, first paragraph).

### Scope

- The failing conclusion concerns the specified seed X; the outside points satisfy the usual half-frequency conclusion; the minima refer to the stated fiber class (Section 1, last paragraph; paragraph after Corollary 2).
