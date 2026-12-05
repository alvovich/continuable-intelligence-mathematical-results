# Minimality and observability of switched linear systems with a fixed switching signal

We answer Conjecture 5.4.9 of Engelaar's thesis on fixed switched linear systems exactly as it was posed: both directions are false, because a minimal realization can have an unobservable tail, and a realization all of whose tails are observable need not be minimal. The conjecture states that a realization with $`l`$ switching times has minimal dimensions if and only if the systems obtained by removing the first $`i`$ modes are observable for $`0\le i\le l-1`$; the thesis records that neither a proof nor a counterexample had been found. [Source thesis, Conjecture 5.4.9](https://fse.studenttheses.ub.rug.nl/25519/)

## Result

A fixed switched linear system $`\Sigma`$ consists of linear systems $`(A_k,B_k,C_k,D_k)`$ with $`n_k\ge0`$ states, $`0\le k\le l`$, jump maps $`J_k:\mathbb R^{n_{k-1}}\to\mathbb R^{n_k}`$ and switching times $`t_1<\dots<t_l`$. Mode $`k`$ is active on $`[t_k,t_{k+1})`$, with $`t_0=-\infty`$ and $`t_{l+1}=\infty`$; there $`\dot x_k=A_kx_k+B_ku`$, $`y=C_kx_k+D_ku`$, and $`x_k(t_k)=J_kx_{k-1}(t_k^-)`$. The input is piecewise continuous and the state in the first mode is arbitrary. A realization has the same switching times and the same set of input-output pairs; it is minimal if each $`n_k`$ is the least one among all realizations. $`\Sigma`$ is observable if solutions with the same input and output have the same states, and $`\Sigma^i`$ is the system without its first $`i`$ modes.

**Theorem.** (a) There is a system with $`l=2`$ that is a minimal realization of itself while $`\Sigma^1`$ is not observable. (b) There is a system with $`l=1`$ that is not a minimal realization of itself while $`\Sigma^0`$ and $`\Sigma^1`$ are observable.

Part (a) refutes the "only if" direction. Part (b) refutes the "if" direction even when the range of $`i`$ is extended to $`0\le i\le l`$. Both systems have one input and one output, and $`t_k=k-1`$.

## The two counterexamples

- **System (a).** The dimensions are $`(0,2,1)`$. Mode 0 has no states and $`y=0`$. Mode 1 is the double integrator $`\dot\xi_0=\xi_1`$, $`\dot\xi_1=u`$ with $`y=0`$. Mode 2 is $`\dot x=0`$, $`y=x`$, and the jump into it is $`x=\xi_0`$. Since mode 0 has no states, every solution has $`y(1)=\int_0^1(1-s)\,u(s)\,ds`$.
- **The kernel is forced.** In any realization, the free response from the first mode gives output $`0`$ at time $`1`$. Inputs equal to $`1`$ on $`[a,b)\subset(0,1)`$ then show that $`\kappa(s)=C_2J_2e^{(1-s)A_1}B_1`$ equals $`1-s`$ on $`(0,1)`$.
- **Minimal dimensions.** If $`n_2=0`$, then $`\kappa=0`$. If $`n_1\le1`$, then $`A_1`$ is a scalar, $`\kappa(s)=\kappa_0e^{c(1-s)}`$ and $`\kappa(\tfrac14)\kappa(\tfrac34)=\kappa(\tfrac12)^2`$. But $`\tfrac34\cdot\tfrac14=\tfrac3{16}\ne\tfrac14`$. So every realization has $`n_1\ge2`$ and $`n_2\ge1`$, and $`(0,2,1)`$ is minimal.
- **An unobservable tail.** In $`\Sigma^1`$ the double integrator is active on $`(-\infty,1)`$ with a free initial state. For $`u=0`$ the solution $`\xi(r)=(r-1,1)`$ reaches $`\xi_0(1^-)=0`$, so mode 2 starts at $`0`$. Its output is $`0`$ at all times, as for the zero solution, with different states.
- **System (b).** Two scalar modes with $`A_k=B_k=D_k=0`$, $`C_k=1`$ and $`J_1=0`$. Each mode outputs its state, so $`\Sigma^0`$ and $`\Sigma^1`$ are observable. The second state is always $`0`$, and dropping it leaves the same input-output pairs. So the dimensions $`(1,0)`$ suffice.

The note adds attributions. The thesis refutes Conjectures 5.4.1 and 5.4.4 by examples, and for $`l=1`$ its Example 5.4.3 already contradicts the "if" part with the printed range. It has no example against the "only if" part, and none against the "if" part with the range $`0\le i\le l`$. Modes without states, used in (a), are allowed by Remark 2.4.6 (iii) of the thesis.

## Formal verification

Lean defines fixed switched systems with finitely many switching times, the integrated solution formula of the thesis (Lemma 2.4.12), realizations, minimality, observability and tails. It proves both parts of the theorem, the dimension lower bounds $`n_1\ge2`$ and $`n_2\ge1`$ for every realization of system (a), and the realization of system (b) with dimensions $`(1,0)`$. In Lean the inputs may also have discontinuities accumulating at $`-\infty`$. The remark of the note that quotes the thesis and the neighbouring example of Hossain and Trenn for the zero initial state are not part of the formal proof.

[Both directions of the conjecture fail](lean/SwitchedObservability/Main.lean#L600 "SwitchedObservability.main") · [System (a) is minimal](lean/SwitchedObservability/Main.lean#L437 "SwitchedObservability.sysA_minimal") · [Its tail is not observable](lean/SwitchedObservability/Main.lean#L449 "SwitchedObservability.sysA_tail_not_observable") · [System (b) is not minimal](lean/SwitchedObservability/Main.lean#L594 "SwitchedObservability.sysB_not_minimal")

[Guide](GUIDE.pdf) · [Research note](switched-observability-conjecture.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SwitchedObservability`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
