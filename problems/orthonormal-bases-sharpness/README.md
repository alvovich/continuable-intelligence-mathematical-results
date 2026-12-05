# When the spark bound for unions of orthonormal bases is sharp

For three or more bases we answer the question of Gribonval and Nielsen of when their spark bound is sharp, exactly as they posed it, in the reading "for which numbers of bases and which coherences, the dimension being free". For $`L\ge3`$, some union of $`L`$ orthonormal bases with coherence $`\mu`$ has spark exactly $`(1+\frac1{L-1})\frac1\mu`$ if and only if $`1/((L-1)\mu)`$ is a positive integer, over the reals and over the complex numbers. Gribonval and Nielsen proved the bound [Bound, Lemma 3](https://hal.science/inria-00071943) and wrote in a later report that for unions of three or more bases "it is not known in general when the estimate is sharp". Before, equality was known for $`L=2^r+1`$ and $`\mu=2^{-rt}`$ in prescribed real dimensions [Shen, Yu, Shen and Li](https://arxiv.org/abs/2109.07782). The other pairs $`(L,\mu)`$ were not found in a search of 24 November 2026.

## Result

A union of $`L`$ orthonormal bases of $`\mathbb R^N`$ or $`\mathbb C^N`$ with coherence $`\mu`$, the largest modulus of the inner product of two different columns, has spark $`Z\ge(1+\frac1{L-1})\frac1\mu`$, where the spark is the smallest number of linearly dependent columns.

**Theorem.** Let $`L\ge3`$ and $`\mu\in\mathbb R`$. There are a dimension $`N`$ and a union of $`L`$ orthonormal bases of $`\mathbb R^N`$ with coherence $`\mu`$ and spark $`(1+\frac1{L-1})\frac1\mu`$ if and only if $`\mu=\frac1{(L-1)m}`$ for a positive integer $`m`$. The same holds over $`\mathbb C`$.

In the case of equality the spark is $`Lm`$, and the proof shows that a shortest dependence takes exactly $`m`$ columns from each basis. The case $`m=1`$, coherence $`1/(L-1)`$, answers the earlier question of the same authors whether the bound can be approached. The dimension is not controlled: the construction uses a very large one.

## How the proof works

- **Necessity by a sum of squares.** A shortest dependence with $`m_l`$ columns in basis $`l`$ satisfies the uncertainty inequality $`\sum_l\frac1{1+\mu m_l}\le L-1`$ of Gribonval and Nielsen. Expanding $`\sum_l\bigl(1-\frac{L-1}L(1+\mu m_l)\bigr)^2/(1+\mu m_l)\ge0`$ with this inequality gives the bound. At equality every square vanishes, so $`\mu m_l=\frac1{L-1}`$ for every $`l`$. All blocks have the same size $`m`$, and $`\mu=\frac1{(L-1)m}`$.
- **Prescribed blocks.** For $`m\ge1`$ explicit real numbers $`\beta`$ give $`Lm`$ vectors $`s_{l,j}`$ that are orthonormal inside each block $`l`$, have the inner product $`-\frac1{(L-1)m}`$ across blocks and sum to zero. They sit in $`Lm`$ coordinates with $`\ell_1`$ norm at most $`4`$.
- **Flat bases.** Over a field with $`q=2^r`$ elements, characters of a rootless binary quadratic form give $`L`$ real orthonormal bases of $`\mathbb R^{q^2}`$ whose cross inner products, also with the standard basis, have modulus $`1/q`$.
- **Rotating in one vector at a time.** In each basis, a reflection exchanges one vector with $`s_{l,j}`$. It fixes the vectors already placed and multiplies the small inner products by at most $`81`$. After $`m`$ stages, with $`q=2^{4\cdot81^mLm}`$, all other cross inner products are below $`\mu`$. So the coherence is $`\mu`$, the $`Lm`$ vectors $`s_{l,j}`$ are a dependence, and by the bound no smaller set is dependent.

For $`L=3`$ the admissible coherences are $`\tfrac12,\tfrac14,\tfrac16,\ldots`$, with sparks $`3,6,9,\ldots`$. For $`\mu=\tfrac13`$ the bound asks for spark $`\tfrac32\cdot3=\tfrac92`$, not an integer, and $`1/(2\mu)=\tfrac32`$ is not an integer either. For $`\mu=\tfrac14`$ the six vectors $`s_{l,j}`$ have the Gram matrix with blocks $`I_2`$ on the diagonal and all other entries $`-\tfrac14`$.

## Formal verification

Lean proves the theorem over $`\mathbb R`$ and over $`\mathbb C`$ as an equivalence for every $`L\ge3`$ and every real $`\mu`$. It also proves the uncertainty inequality, the sum of squares, the necessity statements, the field bases, the reflection estimates, the block vectors and the stage induction. Outside Lean are the reading of the source sentence as a question about $`(L,\mu)`$ and the remark on the literature.

[Coherences with equality, over the reals and complex numbers](lean/BasesSharp/Main.lean#L305 "BasesSharp.main") · [Equality forces equal blocks](lean/BasesSharp/Necessity.lean#L105 "BasesSharp.exists_of_attains") · [The sum of squares](lean/BasesSharp/Necessity.lean#L59 "BasesSharp.blocks_inequality") · [One stage of reflections](lean/BasesSharp/Main.lean#L29 "BasesSharp.Stage.step")

[Guide](GUIDE.pdf) · [Research note](orthonormal-bases-sharpness.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BasesSharp`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
