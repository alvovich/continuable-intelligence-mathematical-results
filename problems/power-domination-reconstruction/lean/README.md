# Reconstruction from the power-domination TAR graph

This Lean project accompanies [the mathematical note](../power-domination-reconstruction.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `PowerDominationRigidity.lean`. The module `SmallCases` holds the small cases of Corollary 3; there `K12` is `K_{1,2}` on the vertex set `Fin 1 ⊕ Fin 2` and `K3` is the complete graph on the same three vertices, and `TARAdj` is the adjacency of the full TAR graph on power-dominating seeds.

## Formal scope

PowerDominationRigidity proves the complete-bipartite seed family,
the fort criterion, no propagation for failed seeds, and the exact
reconstruction up to graph isomorphism. The main theorem is
PowerDominationRigidity.rigid_of_equal_PD_family.
PowerDominationRigidity.aligned_or_single_swap_of_equal_PD_family
gives the adjacency dichotomy and the exact size restriction on the
swapped case.

## Note and Lean

All declarations are in the namespace `PowerDominationRigidity`.

| Note | Lean declarations |
| --- | --- |
| Section 1, the power-dominating seeds of the complete bipartite graph | `Sides.across_pair_fort`, `Sides.across_failed_of_left`, `Sides.across_PD_of_mixed`, `Sides.across_PD_of_left`, `Sides.across_family` |
| Fort criterion and termination of chronologies | `Fort.reach_disjoint`, `exists_terminal`, `fort_of_terminal`, `failed_iff_fort`, `maximal_failure_closed_fort` |
| Lemma 2 | `Family.maximal_failure_iff`, `Family.exists_maximal_failure_excluding`, `Family.minimal_fort_neighborhood_iff`, `Family.closed_compl_of_reach`, `Family.no_propagation`, `Family.initial_fort`, `Family.observed_outside_has_two` |
| Proof of Theorem 1, degree bounds | `Family.singleton_failed`, `Family.three_neighbors`, `Family.degree_lower`, `Family.unobserved_card_lower`, `Family.degree_upper_at_six` |
| Proof of Theorem 1, an omitted pair | `Family.pair_fort`, `Fort.adj_both`, `Family.observed_pair_properties`, `Family.all_pairs_observed`, `Family.left_of_all_pairs`, `Family.complete_of_observed_pair` |
| Proof of Theorem 1, at least two neighbors across | `witnesses_of_no_observed_pair`, `pair_image_subset`, `card_choose_le`, `le_pair_count`, `lt_pair_count`, `degree_two_all`, `not_one_regular_on_three`, `Family.observed_pair_of_cross_degree_two` |
| Proof of Theorem 1, at most one neighbor across | `Family.omitted_vertices_of_low_cross`, `Family.star_of_low_cross`, `Family.opposite_star`, `Family.leaf_cross_complete`, `StarAt.swapped_adjacency`, `Family.swapped_requires_left_three`, `Family.swapped_requires_three` |
| Theorem 1 | `Family.aligned_or_swapped`, `Family.rigid`, `aligned_or_single_swap_of_equal_PD_family`, `rigid_of_equal_PD_family` |
| Proof of Corollary 3, order two: the only graph without isolated vertices is `K_{1,1}` | `eq_top_of_card_two`, `iso_K11_of_card_two` |
| Proof of Corollary 3, `K_{1,2}`: all nonempty seeds succeed, as in `K_3`, so the TAR graph does not determine `K_{1,2}` | `TARAdj`, `tarAdj_eq_of_family_eq`, `powerDominating_of_closed_eq_univ`, `powerDominating_of_one_missing`, `not_powerDominating_empty`, `top_powerDominating_iff`, `K12_powerDominating_iff`, `K12_K3_same_family`, `K12_K3_same_TAR`, `K3_noIsolates`, `K12_noIsolates`, `K12_not_iso_K3`, `K12_not_determined` |

## Outside the Lean project

### Cited from the literature
- The robust TAR relabeling theorem of Curtis, Flagg and Hogben, Theorem 2.23 and Section 3.2, extending the isomorphism results of Bong et al. (proof of Corollary 3).
- Bjorkman et al., Theorem 3.16 and Corollary 3.22, for `K_{1,t}` with `t ≥ 3` and `K_{2,t}` with `t ≥ 2`, and Corollary 3.3: TAR isomorphism determines the order (proof of Corollary 3).

### Reading of the source
- Bjorkman et al. proved the case `a = b = 3` and checked several small bipartitions computationally; Theorem 1 gives a uniform proof for this range of their Conjecture 3.25, Proposition 3.24 and Section 3.3 (first paragraph).
- The description of the power-dominating seeds of the complete bipartite graph is Example 3.10 of Bjorkman et al. (Section 1, second paragraph).
- The fort criterion is Proposition 1 of Smith and Hicks; the minimal fort neighborhoods compare with Section 4.2 of Bläsius, Göttlicher and Schirneck (paragraph before Lemma 2, proof of Lemma 2).
- Power domination is an original X-set parameter in the theorem of Curtis, Flagg and Hogben (proof of Corollary 3).

### Argued in the note
- For `s, t ≥ 3`, the relabeling theorem and Theorem 1 applied to the aligned family show that the power-domination TAR graph of `K_{s,t}` determines `K_{s,t}` among graphs without isolated vertices; with the cited small-side cases this gives the equivalence of Corollary 3 (proof of Corollary 3).
