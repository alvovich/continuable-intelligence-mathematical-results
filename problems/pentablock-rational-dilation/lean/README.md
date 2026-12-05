# Rational dilation fails on the pentablock

This Lean project accompanies the note "Rational dilation fails on the pentablock" by SOTA PROJECT. The question is from S. Pal and N. Tomar, arXiv:2309.15080v3 (Ann. Fenn. Math. 51
(2026), 287-324): does every commuting triple of operators that has the closed pentablock as a
spectral set dilate to a pentablock isometry?

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `PentablockDilation.lean`. The definitions and the two statements are in
`PentablockDilation/Statement.lean`. The theorems are `PentablockDilation.main`, of type
`PentablockDilation.Statement`, and `PentablockDilation.main_strong`, of type
`PentablockDilation.StatementStrong`, in `PentablockDilation/Main.lean`.

## Formal scope

`Statement` says that some pentablock contraction on `EuclideanSpace ℂ (Fin 3)` (von Neumann's
inequality for polynomials) has no pentablock isometric dilation. `StatementStrong` says that some
commuting triple on this space satisfies the inequality for all rational functions with poles off the
closed pentablock and has no dilation to the restriction of a commuting normal triple with joint
spectrum in the closed pentablock. The triple is `(E₁₂, 2 E₁₃, 0)`. Coordinates `(a, s, p)` have the
indices `0, 1, 2`. The dilation space and the space of the normal extension range over two
independent universes. The inclusion of a subspace is an isometric embedding.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `PentablockDilation.main`, `PentablockDilation.main_strong`, `PentablockDilation.triple`, `PentablockDilation.triple_commute`, `PentablockDilation.isRationalSpectralSet_triple`, `PentablockDilation.IsRationalSpectralSet.isSpectralSet`, `PentablockDilation.not_hasDilationIn_triple`, `PentablockDilation.statement_of_strong` |
| `lem:disc` | `PentablockDilation.exists_disc_mem` |
| `lem:derivative` | `PentablockDilation.derivative_bound` |
| `lem:necessary` | `PentablockDilation.HasDilationIn.bound`, `PentablockDilation.HasDilationIn.bound_right` |
| `prop:row` | `PentablockDilation.scaled_row_le`, `PentablockDilation.row_triple` |
| `prop:ball` | `PentablockDilation.ballTriple`, `PentablockDilation.isContractionOf_ballTriple`, `PentablockDilation.ballTriple_defect`, `PentablockDilation.not_hasDilationIn_ballTriple` |
| `prop:spectrum` (a) | `PentablockDilation.jointSpectrum_subset_jointSpectrumIn` |
| `prop:spectrum` (b) | `PentablockDilation.jointSpectrum_eq_jointSpectrumIn_star`, `PentablockDilation.exists_character_of_mem`, `PentablockDilation.mem_jointSpectrum_of_character` |
| `prop:spectrum` (c) | `PentablockDilation.zero_mem_polynomialJointSpectrum`, `PentablockDilation.zero_no_dilation_polynomial_reading` |
| Section 4, the literal reading leaves no isometric dilation of the zero triple | `PentablockDilation.dilates_of_extension`, `PentablockDilation.zero_no_isometric_dilation_polynomial_reading` |
| `prop:spectrum` (d) | `PentablockDilation.isUnitaryOf_pentablock_iff` |
| `prop:shift` | `PentablockDilation.shiftBlock`, `PentablockDilation.shiftBlock_condition`, `PentablockDilation.isUnitaryOf_shift`, `PentablockDilation.zero_mem_polynomialJointSpectrum_shift`, `PentablockDilation.shift_not_polynomial_reading` |
| `prop:spectrum` (e) | `PentablockDilation.isUnitaryOf_shift`, `PentablockDilation.hasIsometricDilation_zero`, `PentablockDilation.HasDilationIn.normal` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, pentablock and its closure as the image of the closed ball | `PentablockDilation.pentablock`, `PentablockDilation.closure_pentablock` |
| Section 2, distinguished boundary and its formula | `PentablockDilation.distinguishedBoundary`, `PentablockDilation.isLeast_distinguishedBoundary_pentablock`, `PentablockDilation.distinguishedBoundary_pentablock` |
| Section 2, spectral sets and contractions | `PentablockDilation.IsSpectralSet`, `PentablockDilation.IsRationalSpectralSet`, `PentablockDilation.IsContractionOf` |
| Section 2, joint spectrum, unitaries, isometries | `PentablockDilation.jointSpectrum`, `PentablockDilation.IsUnitaryOf`, `PentablockDilation.IsIsometryOf` |
| Section 2, dilations | `PentablockDilation.Dilates`, `PentablockDilation.HasDilationIn`, `PentablockDilation.HasIsometricDilation` |
| Section 3, the normal extension of a dilation is a dilation | `PentablockDilation.HasDilationIn.normal` |
| Section 3, the distinguished boundary lies in the closed pentablock | `PentablockDilation.bP_subset` |
| Section 3, Schwarz-Pick inequality at the centre | `PentablockDilation.schwarz_pick` |
| Section 3, bounds on the closed pentablock and for normal triples | `PentablockDilation.bounds_of_mem`, `PentablockDilation.normal_bound` |
| Section 3, the operator `A A* + S S* / 4` of the triple | `PentablockDilation.triple_defect` |
| Section 3, functions of the triple and their norm | `PentablockDilation.polyEval_triple`, `PentablockDilation.norm_modelOp_le` |
| Section 4, polynomial joint spectrum | `PentablockDilation.polynomialJointSpectrum` |
| Section 5, complete spectral sets | `PentablockDilation.IsCompleteSpectralSet`, `PentablockDilation.not_isCompleteSpectralSet_triple` |
| Section 4, spectra relative to other algebras | `PentablockDilation.isNormalTupleIn_of_jointSpectrumIn` |
| Section 4, the zero triple is a contraction | `PentablockDilation.isContractionOf_zero` |

The joint spectrum differs from the words of Definition 1.2 of the source, which takes the spectrum
relative to the norm closed algebra generated by the tuple. Read literally, that definition leaves no
dilation even for the zero triple (`zero_no_dilation_polynomial_reading`). Here `jointSpectrum` is
the right joint spectrum in the algebra of all bounded operators. For commuting normal operators it
is the spectrum relative to the generated C*-algebra, and it is contained in the spectrum relative to
any algebra of operators, so the class of excluded dilations is the largest one.

## Outside the Lean project

Of the remarks of Section 5, the failure of the complete spectral set condition is in Lean
(`not_isCompleteSpectralSet_triple` with the definition `IsCompleteSpectralSet`); the rest is listed here.

### Cited from the literature
* The results quoted in the remarks of Section 5: the Euclidean-ball example of Misra, Pal and Varughese,
  with their credit to Misra and to Misra and Sastry (cited, not read); Example 6.1 and Corollary 6.10 of Meyer with
  the bound of Paulsen (cited, not read; as used by Meyer); the method of Parrott; Proposition 2.18, Theorem 4.2(3),
  Lemma 2.15, Theorems 7.5, 7.6 and Proposition 7.8 of Pal and Tomar; Arveson's theorem (cited, not read; as cited by Jindal and Kumar and by Pal and Tomar, arXiv:2507.14589v2); Theorem 0.1 and Corollary 3.3 of Mandal and Ray on the tetrablock; Propositions
  5.9, 5.10, 5.11 of Pal and Tomar, arXiv:2507.14589v2, on the hexablock; the theorem of Agler (cited, not read; as quoted by Bhowmik); Section 6 and
  Theorem 3.3 of Pal and Paul; Proposition 6.4 of Su and Tomar.
* The standard fact that the joint spectrum of a commuting normal tuple is its Taylor spectrum (Section 4; cited, not
  read, no source is named for it); the note does not use it.

### Reading of the source
* The readings in the remarks of Section 5: that the facts of Pal and Tomar give `(E₁₂, E₁₃, 0)` as a
  pentablock contraction without a pentablock isometric dilation; that the factor `2` comes from their Lemma
  2.15; that by Arveson's theorem the failure of the complete spectral set condition is another form of the
  failure of rational dilation; that no implication from the tetrablock to the pentablock was found in the
  sources cited; and that the sentence after Proposition 5.11 of Pal and Tomar (arXiv:2507.14589v2) transfers a failure on the pentablock
  to the hexablock.
* The remark after Definition 1.2 of Pal and Tomar identifying the polynomial joint spectrum with the Taylor
  joint spectrum (Section 4).

### Scope
* The argument proves the polynomial and the rational spectral set conditions each, and uses neither
  polynomial convexity of the closed pentablock nor the equivalence of the two conditions.
* Dimension two, sufficient conditions for a dilation, and the hexablock are the next questions.
