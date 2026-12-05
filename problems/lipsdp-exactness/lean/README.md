# LipSDP-Neuron on ReLU networks with nonnegative or sign-balanced weights

This Lean project accompanies the note "LipSDP-Neuron on ReLU networks with nonnegative or
sign-balanced weights" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `LipSDPExactness.lean`. The main theorem is `LipSDPExactness.main`, of type
`LipSDPExactness.Statement`; the definitions and the statement are in
`LipSDPExactness/Statement.lean`.

## Formal scope

The semidefinite program is the one of arXiv:1906.04893v2, Theorem 2, with the diagonal multipliers
of Section 2.5 (LipSDP-Neuron) and slopes in `[0, 1]`. `certifiedBounds W` is the set of the numbers
`√ρ` over the feasible pairs. `Balanced W` says that the weights become nonnegative after changing
signs of input coordinates, hidden neurons and output coordinates. For every depth, all widths and
balanced weights `W`, with `‖product W‖` the spectral norm of `W ℓ * ⋯ * W 0`, `Statement` says:

1. `‖product W‖` is the greatest lower bound of `certifiedBounds W`; in particular feasible pairs
   exist.
2. For all biases `‖product W‖` is a Lipschitz bound of the network, and for some biases it is the
   least one: in the balanced case this number is the exact Lipschitz constant for some biases, and
   in general not for all of them (`LipSDPExactness.signPair_gap`).
3. If the weights are nonnegative, it is the exact Lipschitz constant for all biases.
4. If every hidden neuron has a nonzero incoming weight, the greatest lower bound is attained.

Depth zero (one matrix, no activation) and widths equal to zero are included.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `LipSDPExactness.main`, `LipSDPExactness.isGLB_of_balanced`, `LipSDPExactness.lipschitz_of_balanced`, `LipSDPExactness.isLeast_of_le`, `LipSDPExactness.norm_le_of_nonneg`, `LipSDPExactness.attained_of_balanced` |
| `thm:main`, the sentence after it: the largest Lipschitz constant over the biases | `LipSDPExactness.isGreatest_lipschitz` |
| `prop:examples` | `LipSDPExactness.deadNeuron_norm`, `LipSDPExactness.not_attained`, `LipSDPExactness.signPair_balanced`, `LipSDPExactness.signPair_gap` |
| `lem:all` | `LipSDPExactness.norm_le_sqrt`, `LipSDPExactness.feasible_lipschitz`, `LipSDPExactness.norm_le_active` |
| `lem:super` | `LipSDPExactness.feasible_of_supersolution` |
| `lem:neumann` | `LipSDPExactness.exists_pos_mulVec_lt` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the network and its Lipschitz constants | `LipSDPExactness.Weights`, `LipSDPExactness.Biases`, `LipSDPExactness.network`, `LipSDPExactness.lipschitzBounds` |
| Section 1, the product `P` | `LipSDPExactness.partialProduct`, `LipSDPExactness.product` |
| Section 1, `A`, `B` and `M(ρ, T)` | `LipSDPExactness.matA`, `LipSDPExactness.matB`, `LipSDPExactness.matC`, `LipSDPExactness.matM` |
| Section 1, feasible pairs and certified bounds | `LipSDPExactness.Feasible`, `LipSDPExactness.certifiedBounds` |
| Section 1, nonnegative and balanced weights, no zero row | `LipSDPExactness.Nonneg`, `LipSDPExactness.Balanced`, `LipSDPExactness.Nonneg.balanced`, `LipSDPExactness.NoZeroRow` |
| Section 2, the quadratic form of `M(ρ, T)` | `LipSDPExactness.quadForm`, `LipSDPExactness.dotProduct_matM`, `LipSDPExactness.feasible_iff` |
| Section 2, the increment inequality of the ReLU | `LipSDPExactness.relu_increment` |
| Section 2, biases with all neurons active on the unit ball | `LipSDPExactness.activeBias`, `LipSDPExactness.activation_active` |
| Section 3, one layer and the last layer | `LipSDPExactness.layer_le`, `LipSDPExactness.last_le` |
| Section 3, every `ρ` above the squared norm, nonnegative weights | `LipSDPExactness.feasible_of_gt` |
| Section 3, change of signs | `LipSDPExactness.certifiedBounds_signed`, `LipSDPExactness.norm_product_signed` |
| Section 4, activation values on a nonnegative ray | `LipSDPExactness.activation_ray` |
| Section 5, the weights `(1, 1)` and `(2, -4)` are not balanced, norm of the product | `LipSDPExactness.mixedPair`, `LipSDPExactness.mixedPair_not_balanced` |
| Section 4, bounded multipliers | `LipSDPExactness.exists_bound` |

Not used in the note: `LipSDPExactness.matM_one_hidden` (for one hidden layer `matM` is the matrix
(10) of the source, for all slopes), `LipSDPExactness.width_one` (widths 1, 1, 1),
`LipSDPExactness.exists_nonneg`, `LipSDPExactness.exists_balanced` and
`LipSDPExactness.statement_witness` (the classes of weights are inhabited).

## Outside the Lean project

The last sentence of the remark on biases in Section 5 (the weights `(1, 1)` and `(2, -4)` are not balanced, and
the norm of their product is `2`) is in the table above; the rest of the remarks is listed here.

### Cited from the literature
* The remark of Section 1: Proposition 5.10 with Example 5.9 of Combettes and Pesquet (the number `‖W_m ⋯ W_1‖` as a
  Lipschitz constant for separable averaged activations and sign-structured weights), and the network of
  Proposition 2(b) from Grönqvist and Rantzer and from Biertümpfel, Hu and Seiler, with exact constant `1` and
  LipSDP bound `2`.
* The remark on width two in Section 5: the duality of LipSDP-Neuron with the relaxation of Wang, Prakriya and Jha
  and their factor `√(π/2)`, and the exact cases of the max-cut relaxation of order three by Hong, Lee and Wei and by
  Laurent and Poljak.
* The remark on biases in Section 5: the example of Biertümpfel, Hu and Seiler with LipSDP bound `4` and Lipschitz
  constants `2` and `4` for the two biases.
* The remark on several hidden layers in Section 5: Appendix C of Wang, Prakriya and Jha leaves open whether GeoLIP
  has an approximation guarantee independent of the network.

### Argued in the note
* The remark on width two in Section 5: for width two the matrix variable of the relaxation of Wang, Prakriya and Jha
  has order three and unit diagonal; this reduction is ours and links their relaxation to the exact cases of order three
  of Hong, Lee and Wei and of Laurent and Poljak.
* The remark of Section 1: the sign-structured weights of Proposition 5.10 of Combettes and Pesquet include the
  nonnegative weights (all signs `+1`).

### Reading of the source
* The reading in the remark of Section 1 that no semidefinite program occurs in Combettes and Pesquet.
* The record in the remark of Section 1 that the question for which weights LipSDP is exact was not found in the
  sources read and cited in the note; the formulation is ours.

### Scope
* A characterization of the weights, or of the sign patterns, for which LipSDP-Neuron is exact is the next question,
  stated in "Scope and further questions".
* Approximation factors, in particular for several hidden layers, are the next question.
* Activations other than the ReLU, and the formal global Lipschitz constant, are the next question.
