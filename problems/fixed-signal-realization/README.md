# Exact state dimensions for a switched system with fixed switching times

Hossain and Trenn conjectured that their reduction algorithm gives a minimal realization for almost all switching times when the sequence of modes is known. Consider their three-mode Example 19 and fix the switching signal, with positive dwell times. If $`\tau`$ is the middle dwell time, the componentwise smallest state dimensions realizing the zero-state input–output map are

```math
\begin{cases}
(1,2,1), & \cos\tau\ne0,\\ (1,1,1), & \cos\tau=0.
\end{cases}
```

The algorithm’s recursions give $`(1,3,1)`$ at every signal, correcting the printed profile $`(1,3,2)`$ by using the final unobservable subspace $`\ker C_2`$. The proof constructs realizations attaining both minima and derives matching lower bounds. This refutes the almost-everywhere minimality conjecture under the fixed-signal definition in Hossain and Trenn, *Reduced realization for switched linear systems with known mode sequence* (*Automatica* 154, 2023). [Published author copy, Example 19](https://stephantrenn.net/wp-content/uploads/2024/02/HossTren23a.pdf)

## How the lower and upper bounds meet

1. Let $`I(t)`$ be the integral of the input from the initial time and $`a=I(s_1)`$ its value at the first switch. The middle mode rotates two coordinates while integrating the input in the first. The output is $`I(t)`$ on the first two dwells and $`I(t)+a\cos\tau`$ on the last, with the entering mode giving the output at a switch.
2. A scalar integrator suffices on the first and last dwells. In the middle, retain the running integral $`z`$ and a constant memory $`m=a`$. The first reset duplicates the state and the second outputs $`z+m\cos\tau`$. If $`\cos\tau=0`$, the scalar integrator alone realizes the entire output with identity resets.
3. Cut the middle dwell at an interior time $`c`$ and set the future input to zero. The past input can prescribe $`I(s_1)=a`$ and $`I(c)=b`$ independently. The output at one later middle time and one final time is then $`(b,b+a\cos\tau)`$. This fills the plane when $`\cos\tau\ne0`$ and factors through the middle state in every realization, proving the two-dimensional lower bound. A pulse supported within each dwell proves that each mode needs at least one dimension.

## Formal scope and algorithmic comparison

The algorithm propagates reachable spaces forward and unobservable spaces backward. On the printed matrices, the final unobservable space is the plane $`\ker C_2`$ and the middle unobservable space is zero. Substituting into the retained-dimension formula gives $`(1,3,1)`$. The note uses the source's conventions on integrable inputs, the observation interval and switch outputs. Lean verifies the explicit realizations, rank lower bounds and recursion calculation. A fixed-signal realization may depend on the chosen $`\tau`$; requiring one set of reset matrices to work for an interval of dwell times is a different problem.

[Source paper](https://doi.org/10.1016/j.automatica.2023.111065)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](fixed-signal-realization.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Strict dimension comparison in Lean](lean/SwitchedRealization.lean#L8)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake build
```
