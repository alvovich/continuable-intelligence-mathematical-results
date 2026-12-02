# Direct lifts of nowhere-zero flow moves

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
precompiled Mathlib files. The entry point is `ModularFlowLifting.lean`; the module
`ModularFlowLifting/Support.lean` holds the support of adjacent lift pairs
and the small-modulus facts.

All declarations below are in ModularFlowLifting.

| Note | Lean |
| --- | --- |
| Integer and modular flow definitions, selector systems | OrientedGraph, boundary, IsKFlow, IsModularFlow, Lift, Selector |
| Proposition 1, including the extreme representatives | actual_step_choices, directLift_iff |
| Graph of Theorem 2, its order, and the cycle traversals | graph, vertex_count, graph_loopless, graph_no_parallel, outerTour, halfTour |
| Two separate cut obstructions | boundary_odd_cut, no_upper_test, no_lower_test |
| Explicit conserved flows and nonzero edge bounds | first_isKFlow, middle_isKFlow, last_isKFlow |
| Exact signed moves and their endpoint residues | bypass_step_one, bypass_step_two, first_lift, last_lift |
| Distinct modular endpoints and exclusion of every integer cycle edge | initial_modular, target_modular, residues_ne_target, no_adjacent_lifts |
| Combined witness for each natural k ≥ 6 | obstruction_and_bypass |
| Proof of Proposition 1: an adjacent lift pair of a modular edge on C has the same support as its modular difference (reduction of t times a signed indicator preserves its support, since k ∤ t) | lift_difference_congr, not_dvd_step, adjacent_lift_support |
| For k = 3, 4, 5 every modular step has signed value ±1 or ±2; for k = 2 there is at most one nowhere-zero modular flow | small_modulus_step, modular_two_unique |

The formal incidence convention is out minus in. A signed traversal
of a simple cycle is certified by injective vertex and edge labels
with the exact incidence and support. The example uses cycles of
length at least three. The general scalar criterion applies to the
indicator of any nonempty forward cycle with zero boundary, including
a parallel-edge cycle.

## Outside the Lean project

### Cited from the literature

- Goel, Lemma 7.2: the boundary-preserving rounding lemma (paragraph after Proposition 1).
- Goel, Lemmas 7.5–7.6: direct lifting for modular steps of signed value one or two (paragraph after Proposition 1).
- Esperet et al., Theorem 2.3 (Tutte's lifting theorem; also Goel, Lemma 7.3) and Lemma 5.5 (connected lift fibers) (last paragraph of Section 2).

### Reading of the source

- Esperet, Hendrey, Lagoutte, Marseloo, Norin and Steiner ask whether connectedness of the nowhere-zero Z_k-flow reconfiguration graph implies connectedness of the nowhere-zero integer k-flow reconfiguration graph, Problem 2.6 (first paragraph).
- The lift form F = r − ky with y ∈ {0,1}^E and By = Br/k is the residue representation of Goel, Lemma 7.3; Proposition 1 extends Goel's direct lifting analysis of Lemmas 7.5–7.6 to arbitrary c (Section 1).
- Goel proves the small-modulus connectivity implication, Proposition 7.7, using connected lift fibers, Esperet et al., Lemma 5.5 (paragraph after Proposition 1).

### Scope

- The next question is the general connectivity implication for k ≥ 6 (last paragraph of Section 2).

### Argued in the note

- A difference of two integer flows is a nonzero multiple of a signed cycle indicator exactly when its support is a cycle, since conservation forces the same signed increment at every cycle vertex (Section 1, first paragraph).
- Each of the two systems may be tested over the real box [0,1]^E, since the rounding preserves coordinates fixed at 0 or 1 (paragraph after Proposition 1).
- The components of the integer flow graph correspond to those of the modular graph restricted to edges passing one of the two tests (last paragraph of Section 2).
