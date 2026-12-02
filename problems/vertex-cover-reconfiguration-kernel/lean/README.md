# A 2k-vertex kernel for vertex cover reconfiguration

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
precompiled Mathlib files. The entry point is `VertexCoverKernel.lean`.

## Formal results

- `joint_kernel` is the mathematical statement of Theorem 1. The same
  induced vertex set and capacity shift preserve every path-length
  bound in both models. The bound is the sum of the reduced endpoint
  sizes.
- `two_k_kernel` gives the fixed-size statement in terms of the
  original and reduced token numbers. `tar_kernel` gives the analogous
  upper-capacity statement with possibly unequal endpoint sizes.
- `exists_deficiency_crown` and `exists_endpoint_crown` give the
  matching certificate by two applications of Hall's theorem.
  `BipartiteMatching.crown_certificate` checks its alternating-reachability
  construction from the no-augmenting-path condition.
- `EndpointCrown.project_card`, `EndpointCrown.lift_cover`, and
  `EndpointCrown.remainder_card` give the matching lower bound on removed
  tokens, cover lifting, and vertex count. `pad_jump` verifies the
  one-step extension used in the direct jumping argument.
- `EndpointCrown.tar_iff` and `EndpointCrown.tj_iff` give both bounded
  path equivalences at the selected crown. Equal consecutive states
  are allowed in `Within`; deleting them leaves a path of at most
  the indicated length.
- `outside_neighbor_common`, `BipartiteMatching.reached_head`,
  `BipartiteMatching.reached_right_has_predecessor` and `reached_saturated_right`
  give the facts used in Section 1: outside vertices have all neighbors in the
  intersection, the reached head is the neighborhood of the reached body, and
  maximality saturates the head.
- `distinct_neighborhoods`, `at_least_two_neighbors`, `head_card` and
  `subdividedClique_crown` give the absence of leaves, the distinct
  neighborhoods of outside vertices, the head of size m − 2 and the cycle
  matching in the subdivided-clique example.

`constructKernel_correct` verifies the induced kernel returned by the
augmentation algorithm. `kernelWork_poly` gives its polynomial operation
bound. `SubdividedClique.subdividedClique_exact_sizes` verifies the
sizes in the subdivided-clique example.

## Outside the Lean project

### Cited from the literature
- A maximum matching in the bipartite graph between U and D is computed by Hopcroft and Karp (Section 1, third paragraph).
- The factor-two identity of Kamiński, Medvedev and Milanič, Theorem 3.1, applied to complementary independent sets, gives d_TAR,k+1 = 2 d_TJ,k for covers of size k, which with the TAR equality gives the TJ equality (Section 2, paragraph "Token jumping").

### Reading of the source
- Bousquet and Cranston, Section 1, identify the existence of a linear vertex kernel for token-jumping vertex cover reconfiguration as open, following the quadratic bound of Mouawad et al., Theorem 3.2 (paragraph before Theorem 1).
- The alternating closure is the classical crown construction of Abu-Khzam et al., Section 2.4, Theorem 6; Böckenhauer et al., Theorem 14 and Figure 4b, apply it from a supplied cover; see also Casel et al. (Section 1, second paragraph).
- The normalization X ↦ p(X) ∪ H is the global-crown form of the local argument of Lokshtanov and Mouawad, Lemma 9 (Section 2, paragraph "TAR").

### Scope
- For either rule, the distance of an unreachable pair is +∞ (paragraph before Theorem 1).

### Argued in the note
- The directed alternating search after the matching takes linear time in the bipartite input (Section 1, third paragraph).
