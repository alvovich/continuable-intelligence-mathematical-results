# Guarded forest certificates for limit-sure reachability

This Lean project accompanies the note by SOTA PROJECT.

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
precompiled Mathlib files. The entry point is `GuardedReachability.lean`.

## Correspondence with the note

- Forests defines positive labelled edges, roots, drainage and rank cost.
  Selection.drains_one and Selection.drains_exclusive give the partition
  into good and bad forests. Selection.cost_eq_sum verifies that cost is
  the sum of the selected edge ranks.
- ForestExistence.exists_valid_forest proves that a forest exists when
  every state has a positive path to a root: descentForest chooses at
  each nonroot a successor that decreases rootDistance and a positive
  label for that edge, and descentForest_valid shows that it is valid
  (Section 1, third paragraph).
- Weights.normalizedForestWeight and cancel_normalization justify the
  algebraic expansion and cancellation used in equation (1).
- Policy.tendsto_failureRatio_iff proves Theorem 1 for the labelled
  forest quotient. Rounding.roundRanks_feasible is the integer
  realization of any real feasible branch. RankLimits supplies the
  exact leading coefficient after rescaling.
- Policy.failureRatio_le_of_gap proves Theorem 2 at every positive
  parameter at most one, from a verified integer rank gap and the
  stated coefficient sum. Policy.failureRatio_le_of_certificate accepts
  verified bounds on both coefficients. Its unit-gap specialization
  follows from a feasible branch.
- LocalBound.badForests_coefficient_le_local proves the bound
  ∑_B α_B ≤ |U|^{|T|} from local weights when every enabled row at a
  nonroot is nonnegative and sums to one; coefficient_eq_localChoices
  and localChoices_injOn identify each valid forest with its choices
  of a label and a successor at the nonroots (paragraph after Theorem 2).
- Arborescence proves the two-root attachment map and inverse on
  successor maps. Certificates.check_badMinimum proves the acceptance
  or violating-row test from an independently certified minimum.
- Certificates.guarded_refutation, transfer_row and covered_refutation
  prove the guarded conflict rule, transfer across effective graphs,
  and coverage across good branches. Conflict.sound accepts rational
  numeric certificates with the forest premises verified separately.
- GuardExample verifies that the three-state table is stochastic,
  that the split-only support fails, and that the two support extensions
  separate the effects of changing roots and changing the selected
  good forest.
- DirectRatio.direct_valid_iff and direct_bad_iff list the forests of
  the example with d enabled, and direct_failureRatio proves that
  formula (1) gives q_r(ε) = ε/(2(1 + ε)) for r_d = 0, r_a = 1
  (Section 4, third paragraph).

The theorem names above are in the GuardedReachability namespace, with
the three-state example in GuardedReachability.ThreeAction. The file names
identify the modules and are not additional namespace prefixes.

The Lean library proves the stated certificate facts for the effective graph
and labelled quotient. It provides soundness statements for checking
solver output with verified premises.

## Outside the Lean project

### Cited from the literature
- The harmonic tree formula of Pitman and Tang, (1.9), which identifies the failure probability with the ratio of forest sums in equation (1) (Section 2, first paragraph).
- The rank-witness theorem of Asadi, Chatterjee, Saona and Shafiee, Lemma 6: existence of a branch over the supports is equivalent to limit-sure reachability for the fixed update (paragraph after Theorem 2).
- Edmonds' minimum-arborescence algorithm, which supplies the minimum bad cost that `Certificates.check_badMinimum` takes as an independently certified input (Section 3, first paragraph).

### Reading of the source
- The memory product and the blind model of action labels are those of Asadi, Chatterjee, Saona and Shafiee, Corollary 2 and Lemma 1 (Section 1, first paragraph).
- Brice et al., Appendix B.1, develop the forest rank criterion and action-labelled linear inequalities for team games; the note uses the fixed-controller specialization and retains the positive coefficients (Section 2, paragraph before Theorem 1).
- Contracting the artificial edge gives the redirection of Brice et al., Appendix B.1, Algorithm 2 (Section 3, first paragraph).
- Incremental theory conflicts and Farkas multipliers are standard (Dutertre and de Moura); Farkas certificates for quantitative reachability in MDPs are studied by Funke, Jantsch and Baier (paragraph after Proposition 3).

### Scope
- For a start already at a root the success probability is one or zero; the note treats a nonroot start (Section 1, last paragraph).
- For the original bounded-memory problem the update is also a discrete choice (paragraph after Theorem 2).
- The separation is a fixed-branch statement; the next question is the complexity of finding a feasible branch across updates, supports and good forests (Section 3, first paragraph).

### Argued in the note
- After contraction of the bottom strongly connected components, every nonroot state has a positive path to a root, and absorption occurs almost surely for each fixed ε > 0 (Section 1, second paragraph).
- Conditioning on a matching draw couples the blind chain with an original controller; equation (1) is the failure probability when every visited nonterminal pair has a match and an upper bound on the failure of the original controller otherwise (Section 2, paragraph after equation (1)).
