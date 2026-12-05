# LipSDP-Neuron on ReLU networks with nonnegative or sign-balanced weights

We prove a precise form, stated by us, of the question for which weights the semidefinite Lipschitz bound LipSDP-Neuron of Fazlyab, Robey, Hassani, Morari and Pappas is exact: for ReLU networks of any depth whose weights are nonnegative, or become nonnegative after changing the signs of input coordinates, hidden neurons and output coordinates, its optimal value is the spectral norm $`\|P\|`$ of the product $`P=W^\ell\cdots W^0`$ of the weight matrices. The program is the one of Theorem 2 of the source, with one multiplier per hidden neuron [Source paper, §2.4–2.5](https://arxiv.org/abs/1906.04893v2). The number $`\|P\|`$ is due to Combettes and Pesquet, who show that it is a Lipschitz constant for networks with sign-structured weights, without a semidefinite program. In the sources we have read we did not find the question for which weights LipSDP is exact.

## Result

Let $`W^k\in\mathbb R^{n_{k+1}\times n_k}`$ and $`b^k\in\mathbb R^{n_{k+1}}`$, $`0\le k\le\ell`$, and $`x^0=x`$, $`x^{k+1}=\mathrm{relu}(W^kx^k+b^k)`$ for $`k<\ell`$, $`f(x)=W^\ell x^\ell+b^\ell`$. With the block matrices $`A`$ (the $`W^0,\dots,W^{\ell-1}`$) and $`B`$ (the identities on the hidden layers) of the source, and $`T=\mathop{\mathrm{diag}}\nolimits (t^1,\dots,t^\ell)`$, $`t^k\ge0`$,

```math
M(\rho,T)=\begin{bmatrix}A\\B\end{bmatrix}^{\mathsf T}\begin{bmatrix}0&T\\T&-2T\end{bmatrix}\begin{bmatrix}A\\B\end{bmatrix}+\mathop{\mathrm{blkdiag}}\nolimits \bigl(-\rho I_{n_0},0,\dots,0,(W^\ell)^{\mathsf T}W^\ell\bigr).
```

A pair $`(\rho,T)`$ is feasible if $`\rho\ge0`$ and $`M(\rho,T)\preceq0`$; the certified bounds are the numbers $`\sqrt\rho`$, and the optimal value is their infimum. The weights are balanced if there are diagonal sign matrices $`S^0,\dots,S^{\ell+1}`$ with $`S^{k+1}W^kS^k\ge0`$ entrywise for all $`k`$.

**Theorem 1.** Let the weights be balanced. (i) The optimal value of LipSDP-Neuron is $`\|P\|`$. (ii) For every choice of biases the Lipschitz constant of $`f`$ is at most $`\|P\|`$, and for some choice it equals $`\|P\|`$. (iii) If the weights are nonnegative, the Lipschitz constant equals $`\|P\|`$ for every choice of biases. (iv) If none of $`W^0,\dots,W^{\ell-1}`$ has a zero row, the optimal value is attained by a feasible pair.

So for balanced weights the optimal value is the largest, over the biases, of the Lipschitz constants of the network.

**Proposition 2.** For $`\ell=1`$ and widths $`1,2,1`$: (a) for $`W^0=(1,0)^{\mathsf T}`$ and $`W^1=(1,1)`$, $`\|P\|=1`$ and no pair $`(1,T)`$ is feasible, so (iv) needs its condition; (b) $`W^0=(1,-1)^{\mathsf T}`$ and $`W^1=(1,-1)`$ are balanced with $`\|P\|=2`$, while for zero biases $`f(x)=x`$, so (iii) fails for balanced weights.

## How the proof works

- **The quadratic form (Section 2).** $`x^{\mathsf T}M(\rho,T)x=2\sum_k\sum_it^{k+1}_ix^{k+1}_i\bigl((W^kx^k)_i-x^{k+1}_i\bigr)-\rho|x^0|^2+|W^\ell x^\ell|^2`$.
- **Lower bound and soundness, any weights (Lemma 3).** Putting $`x^{k+1}=W^kx^k`$ kills the double sum, so every feasible $`\rho`$ has $`\|P\|^2\le\rho`$. For differences of activations the ReLU makes the double sum nonnegative, so $`\sqrt\rho`$ is a Lipschitz bound for all biases (Theorem 2 of the source). Large biases keep every neuron active on the unit ball, where $`f(x)=Px+\text{const}`$.
- **A feasible pair from a supersolution (Lemma 4).** For nonnegative weights, positive vectors $`v^k`$ with $`W^kv^k\le v^{k+1}`$ and the backward recursion $`p^\ell=(W^\ell)^{\mathsf T}W^\ell v^\ell`$, $`p^k=(W^k)^{\mathsf T}p^{k+1}`$, $`p^0\le\rho v^0`$, give the multipliers $`t^k_i=p^k_i/v^k_i`$; the arithmetic–geometric mean inequality bounds each layer by a telescoping difference.
- **Every $`\rho>\|P\|^2`$ is certified (Lemma 5, Theorem 1(i)).** For $`G=P^{\mathsf T}P\ge0`$ and $`\rho>\|G\|`$ a truncated Neumann series gives $`v>0`$ with $`Gv<\rho v`$; pushing $`v`$ forward with a small $`\varepsilon`$ builds the supersolution. Signs are absorbed by $`x^k\mapsto S^kx^k`$, which does not change the feasible pairs or $`\|P\|`$.
- **Exact constant and attainment (Theorem 1(iii), (iv)).** For nonnegative weights, inputs $`rx`$ with $`x\ge0`$ give $`f(rx)=rPx+O(1)`$, so every Lipschitz bound is at least $`\|P\|`$. Without zero rows, testing the form at $`x^k=2^{-k}P_k\mathbf 1`$ bounds the multipliers, and compactness gives an optimal pair.

For the weights of Proposition 2(b), Theorem 1(ii) and Lemma 3 give biases with Lipschitz constant $`2`$: with $`\lambda=1+\sqrt2+2`$ and $`b^0=(\lambda,\lambda)^{\mathsf T}`$, $`b^1=0`$, both neurons stay active for $`|x|\le1`$ and $`f(x)=2x`$ there; for zero biases $`f(x)=\mathrm{relu}(x)-\mathrm{relu}(-x)=x`$.

## Formal verification

Lean proves Theorem 1 for every depth (also depth zero), all widths (also zero) and all balanced weights, Proposition 2, Lemmas 3, 4 and 5, and the expansion of the block matrix into the quadratic form, with the spectral norm and the semidefinite order of Mathlib; it also proves that the weights $`W^0=(1,1)^{\mathsf T}`$, $`W^1=(2,-4)`$ are not balanced and that their product has norm $`2`$. Outside Lean are the remarks citing the literature: Proposition 5.10 with Example 5.9 of Combettes and Pesquet; the network of Proposition 2(b) from Grönqvist and Rantzer and from Biertümpfel, Hu and Seiler, and the example of the latter in which the Lipschitz constant depends on the biases; the duality of LipSDP-Neuron with the relaxation of Wang, Prakriya and Jha and their factor $`\sqrt{\pi/2}`$, and the exact cases of the max-cut relaxation of order three by Hong, Lee and Wei and by Laurent and Poljak; Appendix C of Wang, Prakriya and Jha, which leaves open whether GeoLIP has an approximation guarantee independent of the network. Argued in the note: that for width two the matrix variable of the relaxation of Wang, Prakriya and Jha has order three and unit diagonal, which links it to the exact cases of order three; and that the sign-structured weights of Combettes and Pesquet include the nonnegative weights. Our reading of the sources: that no semidefinite program occurs in Combettes and Pesquet, and that the question for which weights LipSDP is exact was not found in the sources read. The certificate of Lemma 3(b) for one hidden layer and scalar output was formalized earlier by Koonce, in a public Lean repository; no code from it is used.

[Theorem 1: LipSDP-Neuron is exact for balanced weights](lean/LipSDPExactness/Main.lean#L12 "LipSDPExactness.main") · [The optimal value is the norm of the product](lean/LipSDPExactness/Value.lean#L172 "LipSDPExactness.isGLB_of_balanced") · [Lemma 4: a feasible pair from a supersolution](lean/LipSDPExactness/Layers.lean#L103 "LipSDPExactness.feasible_of_supersolution") · [Proposition 2(b): the gap at zero biases](lean/LipSDPExactness/Sanity.lean#L411 "LipSDPExactness.signPair_gap")

[Guide](GUIDE.pdf) · [Research note](lipsdp-exactness.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `LipSDPExactness`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
