# Minimality and observability of switched linear systems with a fixed switching signal

A conjecture of Engelaar says that a realization of a fixed switched linear system with `l` switching
times is minimal if and only if the systems obtained by removing the first `i` linear systems are
observable for `i = 0, ..., l - 1`. The library proves that both directions fail; the second one also
if `i = l` is included.

## Build

```sh
lake build
```

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SwitchedObservability.Statement`, `SwitchedObservability.main`, `SwitchedObservability.sysA_minimal`, `SwitchedObservability.sysA_tail_not_observable`, `SwitchedObservability.sysB_observable`, `SwitchedObservability.sysB_not_minimal` |
| `prop:a` | `SwitchedObservability.two_le`, `SwitchedObservability.one_le`, `SwitchedObservability.sysA_minimal`, `SwitchedObservability.sysA_tail_not_observable`, `SwitchedObservability.sysA_dimensions` |
| `prop:b` | `SwitchedObservability.sysB_observable`, `SwitchedObservability.sysC_realization`, `SwitchedObservability.sysB_not_minimal` |
| `lem:flow` | `SwitchedObservability.free_zero`, `SwitchedObservability.kernel_eq` |

The remark of the note that quotes the literature is not checked in Lean.
