# A continuous path of passive projections with divergent products

R. Dahya asked whether products with time-dependent passive monitoring converge along self-similar systems of partitions (arXiv:2501.16314v6, §7.4, Problem 7.5). The directed set of finite partitions, ordered by refinement, admits a counterexample already for identity evolution on $`\mathbb C^2`$. [Source paper](https://arxiv.org/abs/2501.16314v6)

Set $`\theta(0)=0`$ and $`\theta(t)=t^{1/4}\cos(\pi/t)`$ for $`0\lt t\le1`$. Project orthogonally onto $`u_t=(\cos\theta(t),\sin\theta(t))`$. These rank-one projections are norm-continuous and passive for identity evolution. For any partition, the chronological product sends $`u_0`$ to $`u_1`$ times the product of the cosines of successive angle increments.

Every base partition has refinements making this output arbitrarily close to $`u_1`$ and refinements making it arbitrarily close to $`0`$. The two incompatible limits on the same input rule out strong convergence of the net. The guide also distinguishes passivity from Dahya’s additional absorption condition for measurements.

## How to get both limits above an arbitrary partition

Write $`d_j=\theta(t_j)-\theta(t_{j-1})`$ and $`Q=\sum_j d_j^2`$. The output on $`u_0`$ is $`Cu_1`$ with $`C=\prod_j\cos d_j`$. The same angle function supplies refinements producing either extreme.

- **Near $`u_1`$.** On each edge with distinct endpoint angles, continuity provides an intermediate time with their mean angle. Splitting there replaces $`d_j^2`$ by $`2(d_j/2)^2`$. Repeating the subdivision makes $`Q`$ arbitrarily small. Telescoping the product of cosines gives $`|1-C|\le Q/2`$.
- **Near zero.** Before the first positive node of the base partition, insert the reciprocal times $`1/k`$ for $`n^2\le k\le 2n^2`$. Their angles alternate between signs with absolute values $`k^{-1/4}`$. The individual increments get uniformly small, but the sum of their squares grows at least as $`n/2`$. Each cosine on this block is bounded above by $`\exp(-2d_j^2/\pi^2)`$, so $`|C|\le\exp(-n/\pi^2)`$ regardless of the other factors.

Convergence of a net would put every sufficiently late refinement in a single neighborhood of its limit. Choosing small disjoint neighborhoods of $`0`$ and $`u_1`$ contradicts this condition. This argument also explains why merely finding two sequences of partitions, without controlling refinements above a prescribed base, would leave a gap.

## Formal scope

Lean proves continuity and rank of the projections, the product identity, both refinement constructions and the failure of strong convergence. It also verifies that imposing $`PQ=Q`$ for all pairs collapses the products for identity evolution. The note checks the self-similarity of the finite partition system and compares the construction with an earlier infinite-dimensional example of Matolcsi and Shvidkoy. Its two-dimensional example uses the passivity condition in Dahya’s problem.

[Failure of strong convergence in Lean](lean/PassiveProjectionProducts/Projections.lean#L160)

[Guide](GUIDE.pdf) · [Research note](passive-projection-products.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
