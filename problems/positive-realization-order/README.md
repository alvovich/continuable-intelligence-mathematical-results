# Minimum positive realization order at quarter-turn poles

H. Taghavian and J. Sjölund study minimum-size positive Markov realizations (CDC 2025, arXiv:2502.21102v3). This note treats sequences with reduced transfer denominator $`(z-1)(z^2+r^2)`$. A positive realization of size $`n`$ writes the sequence as $`h_j=c^{\mathsf T}A^j b`$ with entrywise nonnegative $`A,b,c`$ and $`n`$ states. [Source paper](https://arxiv.org/abs/2502.21102v3)

At $`r^2=1/3`$, a three-state positive realization exists exactly when all three quantities

```math
h_0,\qquad (3h_1-h_0)/2,\qquad (9h_2-6h_1+h_0)/4
```

are nonnegative. The poles can thus stay fixed while the minimum positive order changes. For the family with transfer function $`G_{r,a}(z)=1/(z-1)+(a/r^2)/(z^2+r^2)`$, $`0\lt a\le1`$, at this same radius the minimum is three when $`a\le2/9`$ and four when $`a\gt 2/9`$. The note also computes the order for a cosine family and supplies a nonnegative-rank certificate for four states.

## From poles to a realization

A realization factors each finite Hankel block $`H_{ij}=h_{i+j}`$ into rows $`c^{\mathsf T}A^i`$ and columns $`A^j b`$. With the stated reduced denominator the leading three-by-three block is nonsingular, so three states are necessary. If a three-state realization exists, Cayley–Hamilton supplies a monic recurrence. The nonsingular block forces that recurrence to coincide with the reduced denominator. In particular $`\mathop{\mathrm{tr}}\nolimits A=1`$ and $`\mathop{\mathrm{tr}}\nolimits(A^2)=1-2r^2`$.

For entrywise nonnegative $`A`$, expanding the trace gives $`\mathop{\mathrm{tr}}\nolimits(A^2)\ge\sum_i A_{ii}^2\ge(\mathop{\mathrm{tr}}\nolimits A)^2/3`$. Hence $`r^2\le1/3`$. At the boundary equality forces the three diagonal entries to be $`1/3`$. The matrix $`P=(3A-I)/2`$ is then nonnegative, and its first three input–output moments must be nonnegative. Expanding them in powers of $`A`$ produces the three quantities displayed above.

Conversely, call those quantities $`m_0,m_1,m_2`$. Take $`P`$ to be the cyclic permutation of the three coordinate vectors, take $`A=(I+2P)/3`$, and set $`b=e_1`$, $`c=(m_0,m_1,m_2)^{\mathsf T}`$. This is an explicit positive realization. Matching the first three moments and the recurrence proves equality at every subsequent index.

## Formal scope

Lean starts the criterion from the reduced Laurent denominator and checks the all-index witnesses. For $`G_{r,a}`$ on the boundary the three test values are $`1`$, $`1+9a/2`$ and $`1-9a/2`$, which gives the jump quoted above once the four-state companion is included. Its least Markov companion order stays four on either side. The paper’s earlier pole criterion applies outside the three-state spectral region. The present coefficient criterion resolves the boundary, and its interior conclusions concern the explicit families in the note. The code also proves that a common positive rescaling of the poles into the open unit disk preserves the relevant orders.

[Three-state criterion at the boundary radius in Lean](lean/PositiveRealizationOrder/Reciprocal.lean#L117)

[Guide](GUIDE.pdf) · [Research note](positive-realization-order.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
