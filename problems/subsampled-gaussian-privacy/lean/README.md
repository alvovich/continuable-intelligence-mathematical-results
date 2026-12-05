# Two conjectures on the privacy curves of the subsampled Gaussian mechanism

This Lean project accompanies the note "Two conjectures on the privacy curves of the subsampled
Gaussian mechanism" by SOTA PROJECT. The questions:

* Conjecture 4.3 of Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha, Zhang, arXiv:2403.17673v2
  (Conjecture 3.3 of doi 10.29012/jpc.998): the two thresholds of their Theorem 4.2 coincide;
* Conjecture 12 of Lebeda, Regehr, Kamath, Steinke, arXiv:2405.20769v2: the curve under the remove
  relation dominates the curve under the add relation, under composition.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SubsampledGaussian.lean`. The definitions and the two statements are in
`SubsampledGaussian/Statement.lean`. The theorems are `SubsampledGaussian.main_crossing`, of type
`SubsampledGaussian.StatementCrossing`, and `SubsampledGaussian.main_addRemove`, of type
`SubsampledGaussian.StatementAddRemove`, in `SubsampledGaussian/Main.lean`. The folder `Ehrhard`
contains the proof of the Ehrhard concavity theorem.

## Formal scope

The statements are about pairs of measures. The passage from the mechanisms to the pairs (dominating
pairs, subsampling, composition) is a theorem of the sources (the places are listed under "Cited from the
literature") and is not formalized.

| Note | Lean declarations |
| --- | --- |
| `thm:crossing` | `SubsampledGaussian.main_crossing`, `SubsampledGaussian.exists_crossing`, `SubsampledGaussian.existsUnique_crossing`, `SubsampledGaussian.deltaP_one` |
| `thm:order` | `SubsampledGaussian.main_addRemove`, `SubsampledGaussian.deltaAdd_gamma_zero`, `SubsampledGaussian.deltaAdd_gamma_one`, `SubsampledGaussian.deltaAdd_le_deltaRemove` (the step for `0 < γ < 1`, with the hypothesis of Ehrhard's inequality) |
| `thm:ehrhard` | `Ehrhard.ehrhard_sublevel`, `Ehrhard.sum_convex`, `Ehrhard.lemmaE` |
| `lem:interval` | `Ehrhard.three_points`, `Ehrhard.interval_ehrhard`, `Ehrhard.interval_isoperimetry` |
| `lem:line` | `Ehrhard.line_ehrhard`, `Ehrhard.line_isoperimetry` |
| `lem:halving` | `Ehrhard.halving`, `Ehrhard.first_step`, `Ehrhard.halving_step` |
| `prop:functional` | `Ehrhard.plane_ehrhard`, `Ehrhard.functional_ehrhard` |
| `prop:family` | `Ehrhard.ehrhard_family` |
| `lem:dictionary` (a) | `SubsampledGaussian.deltaRemove_eq`, `SubsampledGaussian.deltaAdd_eq`, `SubsampledGaussian.deltaD_eq_integral` |
| `lem:dictionary` (b) | `SubsampledGaussian.put_prodLik_eq`, `SubsampledGaussian.put_lik_eq` |
| `lem:dictionary` (c) | `SubsampledGaussian.lik_symm` |
| `lem:dictionary` (d) | `SubsampledGaussian.deltaRemove_sub`, `SubsampledGaussian.deltaAdd_sub` |
| `lem:signs` | `SubsampledGaussian.crossingData_gaussian`, `SubsampledGaussian.tailGap_pos_of_lt`, `SubsampledGaussian.crossingData` |
| `lem:crossing` | `SubsampledGaussian.CrossingData`, `SubsampledGaussian.CrossingData.nonneg_after`, `SubsampledGaussian.CrossingData.exists_crossing` |
| `lem:volatility` | `SubsampledGaussian.exists_put_eq` |
| `lem:ends` | `SubsampledGaussian.call_prodLik_lt`, `SubsampledGaussian.tailGap_pos_of_large` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the divergence and its second definition | `SubsampledGaussian.hockeyStick`, `SubsampledGaussian.hockeyStick_eq_integral_rnDeriv` |
| Section 1, the measures | `SubsampledGaussian.gaussian`, `SubsampledGaussian.subsampled`, `SubsampledGaussian.power`, `SubsampledGaussian.isProbabilityMeasure_subsampled`, `SubsampledGaussian.isProbabilityMeasure_power` |
| Section 1, the curves | `SubsampledGaussian.deltaD`, `SubsampledGaussian.deltaP`, `SubsampledGaussian.deltaRemove`, `SubsampledGaussian.deltaAdd`, `SubsampledGaussian.deltaAddRemove` |
| Section 1, the two conjectures | `SubsampledGaussian.Separates`, `SubsampledGaussian.StatementCrossing`, `SubsampledGaussian.StatementAddRemove` |
| Section 2, the form without quantiles | `EhrhardInterface.EhrhardConcave`, `EhrhardInterface.LemmaE` |
| Section 2, the case `k = 1` | `SubsampledGaussian.addRemove_one` |
| Section 2, strict inequality at `ε = 0` | `SubsampledGaussian.deltaP_zero_lt` |
| Section 3, the Mills bound and the monotone ratio | `Ehrhard.mills`, `Ehrhard.mills_antitone` |
| Section 3, approximation by compact intervals | `Ehrhard.compact_core` |
| Section 3, symmetrization and rotation | `Ehrhard.symm_adm`, `Ehrhard.symm_down`, `Ehrhard.symm_cone`, `Ehrhard.rot_adm` |
| Section 3, the bounds over the point zero | `Ehrhard.upper`, `Ehrhard.lower` |
| Section 4, likelihood ratios and their means | `SubsampledGaussian.lik`, `SubsampledGaussian.prodLik`, `SubsampledGaussian.integral_lik`, `SubsampledGaussian.integral_prodLik` |
| Section 4, expected excess and its difference | `SubsampledGaussian.call`, `SubsampledGaussian.call_sub`, `SubsampledGaussian.gap`, `SubsampledGaussian.tailGap`, `SubsampledGaussian.continuous_gap` |
| Section 4, convexity of the log-likelihood | `SubsampledGaussian.hasDerivAt_deriv_ell`, `SubsampledGaussian.ehrhardConcave_logLik` |

The intervals of `lem:line` are order-connected sets. The product measures are indexed by `Fin k`.
`lemmaE` is the instance of `sum_convex` used for the log-likelihood.

Not claimed in Lean:

* the remarks of the note, except the case `k = 1`; in particular dominating pairs, adjacency
  relations and the composition of mechanisms;
* the value of the crossing point, sampling rates other than `1 / T` in `thm:crossing`;
* the Ehrhard inequality for general Borel sets, its equality cases;
* shuffling, the substitution relation, random allocation;
* any statement about the literature.

## Outside the Lean project

### Cited from the literature
* The passage from the mechanisms to the pairs (first remark of Section 1): Section 3 of Chua, Ghazi, Kamath, Kumar,
  Manurangsi, Sinha and Zhang, arXiv:2403.17673v2 (Propositions 2.1 and 2.2 of the journal version, doi:10.29012/jpc.998),
  that `(P_1, Q)` and `(P_{1/T}^T, Q^T)` are tightly dominating pairs for deterministic and for Poisson batches under
  zero-out adjacency and that the curve of a tightly dominating pair is the maximum of the two divergences; Proposition 9
  with Theorem 8 of Lebeda, Regehr, Kamath and Steinke, arXiv:2405.20769v2, that the datasets `(0, ..., 0, 1)` and
  `(0, ..., 0)` give dominating pairs for Poisson subsampling, so that the curves of the `k`-fold composition under the
  remove, add and add/remove relations are `δ^R`, `δ^A` and `δ^{A/R}`; and Theorems 10 and 11 of Zhu, Dong and Wang,
  arXiv:2106.08567v3, to which Lebeda et al. attribute the steps on subsampling and composition.
* The questions quoted in Section 1: Theorem 4.2 and Conjecture 4.3 of Chua et al. (Theorem 3.2 and Conjecture 3.3 of
  the journal version) and Conjecture 12 of Lebeda et al.
* Ehrhard's inequality for convex sets, its extensions by Latała and by Borell, the statement on sublevel sets of convex
  functions as Ehrhard's (1984), and symmetrization in Gauss space due to Ehrhard (cited, not read; as reported by van
  Handel, arXiv:1605.00285, and by Fernández-Unzueta, Melbourne and Palafox-Castillo, arXiv:2510.06676v1); van Handel's
  proof by a stochastic game and Lemma 3.1 of Fernández-Unzueta et al. (remark after Theorem 3).
* The Lean developments `EhrhardGaussian` (LeanPool, commit ebaad62) and `GaussianPropeller` (openai/math, commit
  f570285), read for the route; no code is used (remark after Theorem 3).
* The earlier results of the remark of Section 1: Theorem 4.2 of Chua et al. (both ends), Proposition 30 of Zhu, Dong and
  Wang (`k = 1`), Theorem 5 of Mironov, Talwar and Zhang (arXiv:1908.10530), and the section "No Worst-case Pair" and
  the proof of Proposition 11 of Lebeda et al. (crossings for other mechanisms at `k = 2`).
* The conjectures not touched (last remark): Conjecture 3.2 of Chua et al. (Conjecture 2.3 of the journal version), called
  "currently open" by Takagi and Liew (arXiv:2604.28032v1); the text of Mausberg (GitHub, commit 02a4493) stating with
  a proof that the pair does not dominate, read, its Lean development not rebuilt; the sentence of Lebeda et al. on the
  substitution relation; Conjecture (Uniqueness) and problem O1 of Che and Xu (arXiv:2609.01944v1).

### Reading of the source
* That Lemma `lem:ends` plays the part of the two ends of Theorem 4.2 of Chua et al. (remark of Section 1).

### Argued in the note
* For `k = 1`, Theorem `thm:order` follows from Proposition 30 of Zhu, Dong and Wang (remark of Section 1); this case is
  also proved in Lean.
