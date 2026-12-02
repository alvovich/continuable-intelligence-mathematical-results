# Rank-one approximation of a two-letter word Hankel operator

Lacroce, Panangaden and Rabusseau ask for a spectral-norm optimal approximation of a multiletter automaton’s Hankel matrix at prescribed lower rank. The two-letter series below separates rank-one approximation with the word Hankel constraint from unrestricted rank-one approximation. [Source paper, §4](https://arxiv.org/abs/2206.00172v1)

## Result

On the full real square-summable space of words over $`\{a,b\}`$, including the empty word $`\varepsilon`$, let $`H_f(u,v)=f(uv)`$, where $`f(\varepsilon)=f(ab)=1`$, $`f(ba)=-1`$, and all other coefficients vanish. The least operator-norm approximation error is $`1`$ among bounded operators of rank at most one and $`\sqrt2`$ among bounded word Hankel operators of rank at most one. Both minima are attained.

## Where the two minima come from

- **Force a relation on a rank-one series.** Every two-by-two minor of a rank-at-most-one word Hankel operator vanishes. Taking rows $`(\varepsilon,u)`$ and columns $`(\varepsilon,v)`$ gives $`g(\varepsilon)g(uv)=g(u)g(v)`$. If $`g(\varepsilon)=0`$, the choice $`u=v`$ forces every coefficient to vanish. Otherwise the right side is symmetric in $`u,v`$, giving $`g(ab)=g(ba)=c`$. The empty-word column of the residual has squared norm at least $`(1-c)^2+(-1-c)^2=2+2c^2`$.
- **Attain the structured minimum.** Take $`g=\delta_\varepsilon`$. Its operator is the projection onto $`e_\varepsilon`$. Subtracting it leaves squared output norm $`(x_{ab}-x_{ba})^2+x_a^2+x_b^2+2x_\varepsilon^2`$, bounded above by $`2\|x\|^2`$. Together with the minor calculation this gives $`\sqrt2`$ on the full Hilbert space.
- **Remove the Hankel constraint.** On the plane spanned by the one-letter vectors, $`H_f`$ is an isometry sending $`(p,q)`$ to $`(q,-p)`$. Every rank-one competitor kills a unit vector in this plane, so its error is at least one. Put $`v=2e_\varepsilon+e_{ab}-e_{ba}`$. Direct substitution shows that $`x\mapsto\langle x,v\rangle v/3`$ has residual norm at most one. The full list of positive singular values is $`(2,1,1,1)`$.

The cited finite-rank realization theorem identifies the original series with a real weighted finite automaton. Its optimal one-state approximation here has unit initial and terminal weights and zero transition weights. The optimizer has norm one on the full word space and vanishes under projection of the output onto the positive-length words, making the role of the empty word explicit.

## Formal verification

The Lean operators act on the full real square-summable word space. The formalization proves both attained minima, the singular values, the one-state realization of the optimizer and the effect of projecting away the empty-word row.

[Attained optimum for rank-one word Hankel approximation](lean/WordHankelGap/Basic.lean#L404) · [Attained unrestricted optimum](lean/WordHankelGap/Basic.lean#L412)

[Guide](GUIDE.pdf) · [Research note](word-hankel-rank-one.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `WordHankelGap`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
