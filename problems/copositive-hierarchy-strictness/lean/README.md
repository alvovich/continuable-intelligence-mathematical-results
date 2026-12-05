# Parrilo's hierarchy over the copositive cone is strict at every step

This Lean project accompanies the note "Parrilo's hierarchy over the copositive cone is strict at
every step" by SOTA PROJECT. The questions are from J. Shen and H. Zhong,
arXiv:2608.27743v1, Remark 8.2 and Conclusions (`n = 5`, two formulations), and from A. Gulati,
I. Nechita and S.-J. Park, arXiv:2509.15201v4, Question 8.21 (`n ≥ 5`).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CopositiveHierarchy.lean`. The definitions and the three statements are in
`CopositiveHierarchy/Statement.lean`. The theorems are `CopositiveHierarchy.main_strict`,
`CopositiveHierarchy.main_orbit` and `CopositiveHierarchy.main_all`.

## Formal scope

`parrilo n r` is the set of symmetric real `n × n` matrices `M` such that
`(∑ xᵢ²) ^ r * ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares (`IsSumSq`) in `MvPolynomial (Fin n) ℝ`.
`StatementStrict` says that for every `r` some matrix lies in `parrilo 5 (r + 1)` and not in
`parrilo 5 r`. `StatementOrbit` says that for every `s ≥ 1` some positive diagonal matrix `D` has
`s` as the least `r` with `D H D ∈ parrilo 5 r`, where `H` is the Horn matrix. `StatementAll` says
that `parrilo n r ⊂ parrilo n (r + 1)` for `n ≥ 5` and `r ≥ 1`. Indices run from `0` to `n - 1`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` (a) | `CopositiveHierarchy.main_strict` |
| `thm:main` (b) | `CopositiveHierarchy.orbit_one_parameter`, `CopositiveHierarchy.main_orbit` |
| `thm:main` (c) | `CopositiveHierarchy.ssubset_all`, `CopositiveHierarchy.main_all` |
| `lem:scaled` | `CopositiveHierarchy.scaled_mem_iff` |
| `lem:one` | `CopositiveHierarchy.weight_mul_horn`, `CopositiveHierarchy.isSumSq_weight_mul_horn`, `CopositiveHierarchy.horn_mem` |
| `lem:horn` | `CopositiveHierarchy.not_isSumSq_horn`, `CopositiveHierarchy.isSumSq_of_sq_mul`, `CopositiveHierarchy.not_isSumSq_pow_mul_horn` |
| `lem:closed` | `CopositiveHierarchy.isHomogeneous_of_sq_le`, `CopositiveHierarchy.isSumSq_iff`, `CopositiveHierarchy.isClosed_isSumSq` |
| `lem:mult` | `CopositiveHierarchy.eventually_isSumSq`, `CopositiveHierarchy.pos_of_nonneg`, `CopositiveHierarchy.eventually_powVec_mem` |
| `lem:dup` | `CopositiveHierarchy.submatrix_mem_iff` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the cones and the Horn matrix | `CopositiveHierarchy.copositive`, `CopositiveHierarchy.parrilo`, `CopositiveHierarchy.horn` |
| Section 1, the cones increase and lie in the copositive cone | `CopositiveHierarchy.parrilo_mono`, `CopositiveHierarchy.parrilo_subset_copositive` |
| Section 1, strict inclusion in the form with a witness | `CopositiveHierarchy.ssubset_iff` |
| Section 2, weights | `CopositiveHierarchy.weight` |
| Section 2, the parallelogram law, divisibility by a variable | `CopositiveHierarchy.parallelogram`, `CopositiveHierarchy.exists_eq_X_mul` |
| Section 3, the cone of binary forms | `CopositiveHierarchy.binaryCone`, `CopositiveHierarchy.powVec`, `CopositiveHierarchy.leftVec`, `CopositiveHierarchy.rightVec` |
| Section 3, the ray of weights and the level it leaves and enters | `CopositiveHierarchy.isSumSq_ray`, `CopositiveHierarchy.exists_ray` |
| Section 3, positive multiples | `CopositiveHierarchy.smul_mem_iff` |
| Section 4, parts of a polynomial even and odd in the last variable | `CopositiveHierarchy.exists_even_odd`, `CopositiveHierarchy.exists_isSumSq_duplicate` |
| Section 4, from `n` to `n + 1` | `CopositiveHierarchy.ssubset_succ` |

`CopositiveHierarchy.one_mem`, `CopositiveHierarchy.horn_copositive` and
`CopositiveHierarchy.parrilo_zero` are checks of the definitions.

## Outside the Lean project

### Cited from the literature
* The remark on the literature: the hierarchy of Parrilo and `H ∈ K_5^(1)` (cited, not read); Theorem 3.8 of Laurent
  and Vargas on the scalings in `K_5^(1)`; the theorems of Dickinson, Dür, Gijben and Hildebrand and of Schweighofer and
  Vargas (cited, not read; as stated by Shen and Zhong); Theorems 8.1, 3.1, 4.1 and 5.1 of Shen and Zhong
  (arXiv:2608.27743v1) and the archive of their later article.
* What Gulati, Nechita and Park derive from an affirmative answer to their question (their formula (35) and Dicke
  states).

### Reading of the source
* That the condition of Theorem 3.8 of Laurent and Vargas, in terms of `w_i = 1 / d_i`, is the one of `lem:one`, of
  which the note proves the sufficient half with the same certificate (remark on the literature).
* That of "equivalently" in the quotation of Shen and Zhong only the direction from part (b) to part (a) is used
  (remark on the literature).

### Argued in the note
* The proof of the note uses none of the results cited in the remark on the literature.

### Scope
* Explicit values of the scaling, and certificates in exact arithmetic for a given step, are the next question; so
  is one uniform explicit construction for every step (the third question in the Conclusions of Shen and Zhong).
* The coefficient hierarchy of Section 9 of Shen and Zhong, and the stability bounds of graphs of the second question
  in their Conclusions, are the next question.
* Matrices with unit diagonal (Question 5.1 of Laurent and Vargas, arXiv:2205.05381v1) are the next question.
* Statements about `n ≤ 4` lie outside the theorem and are a further question.
