# An inequality for the two-by-two constant of a sector

This Lean project accompanies the note "An inequality for the two-by-two constant of a sector" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SectorTwo.lean`. The main theorem is `SectorTwo.main`, of type
`SectorTwo.Statement`; the definitions and the statement are in `SectorTwo/Statement.lean`.

## Formal scope

The last sentence of Remark 5.16 of arXiv:2611.01503v2, left numerical there, is proved for
the function printed in that remark. `Statement` says: for `0 < α < π/4`, `phi α y ≤ bound α` for all
`y > 0`, `bound α = √(3 / (1 + 8 α² / π²)) < 2 ^ (1 - 2 α / π)`, the values `phi α y`, `y > 0`, are
bounded above, and their supremum is smaller than `2 ^ (1 - 2 α / π)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SectorTwo.main`, `SectorTwo.phi_le` |
| `lem:trig` | `SectorTwo.sin_sq_le` |
| `lem:exp` | `SectorTwo.three_lt` |
| `lem:pow` | `SectorTwo.pow_sub_pow_ge` |
| `prop:taylor` | `SectorTwo.taylor_sign` |
| Section 1, the definitions | `SectorTwo.phi`, `SectorTwo.bound`, `SectorTwo.Statement` |
| Section 1, the values at `π/4`, positivity | `SectorTwo.bound_at_quarter`, `SectorTwo.phi_pos` |

Not claimed in Lean: that the supremum is the constant of the sector for `2 × 2` matrices (Crouzeix
2004, cited, not read; as quoted by arXiv:2611.01503v2, Remark 5.16), any statement about matrices or operators, the optimal constant
of the sector, and the remarks of the note.
