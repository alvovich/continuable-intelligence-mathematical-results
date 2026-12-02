# A Hamilton cycle for PSD zero forcing on the gem

This Lean project accompanies [the mathematical note](../psd-tar-hamilton-cycle.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `PSDTAR.lean`.

## Formal scope

PSDTAR proves the exact forcing family for the gem, the rank counts
and Hamiltonicity of the full 22-vertex graph. The main declarations are
PSDTAR.gem_forces_iff, PSDTAR.gem_tar_isHamiltonian,
PSDTAR.cappedGem_no_hamiltonianCycle, and
PSDTAR.minimal_connected_at_three.

## Note and Lean

All declarations are in the namespace `PSDTAR`.

| Note | Lean declarations |
| --- | --- |
| Definitions: PSD forcing through the white components and the token-addition-removal graph | `whiteGraph`, `CanForce`, `tar`, `tar_adj_iff` |
| Proof of Theorem 1, monotonicity of forcing | `CanForce.mono`, `force_of_region`, `Forces.mono`, `Forces.terminal_superset_eq_univ` |
| Proof of Theorem 1, the six forcing chronologies and the five stalled sets | `gem_forcing_pairs`, `gem_stalled`, `not_forces_of_two_neighbors` |
| Theorem 1, the forcing family and its minimal sets | `gem_forces_iff`, `gem_minimal_iff` |
| Theorem 1, the count of 22 vertices | `mem_gemFamily_iff`, `gemFamily_card`, `gem_forcing_card` |
| Theorem 1, the Hamilton cycle (1) | `gemCycle_support`, `gemCycle_length`, `gemCycle_isHamiltonianCycle`, `mem_cycleSets_iff`, `gem_tar_isHamiltonian` |
| The role of the size cap: counts 6, 10, 5, 1, no Hamilton cycle at caps 2, 3, 4, connectivity of the minimal sets at cap 3 | `gem_forcing_rank_counts`, `cappedGem_no_hamiltonianCycle`, `minimal_connected_at_three` |

## Outside the Lean project

### Reading of the source
- Curtis, Flagg and Hogben ask for a graph whose PSD zero forcing sets admit a Hamilton cycle under token addition and removal, Section 4.1 (Section 1, first paragraph).
- The forcing rule and the graph of PSD forcing sets follow their conventions, Section 1.2 and Definition 2.3 (paragraph "Definitions").
