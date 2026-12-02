# The exact cost of one-bit memory in three-position tracking

Kutay, Eryilmaz and Shroff ask how much optimal discounted value is lost as the controller’s memory capacity varies in a partially observed model. Their counting argument for beacon–odometry tracking leaves a gap when the memory alphabet neither divides nor covers the position alphabet. The smallest one-bit instance has three positions. [Source paper, Appendix C](https://arxiv.org/abs/2611.03414v1)

## Result

A walker starts uniformly on $`\mathbb Z/3\mathbb Z`$ and takes independent steps uniform on $`\{-1,0,1\}`$. An initial beacon gives its position. Each subsequent reading reports the position with probability $`q`$ or the increment otherwise. Independently, an erasure with probability $`p`$ removes the numerical value and leaves the sensor type visible. The controller guesses the position at every time. It receives one point for a correct guess and has no access to the realized rewards.

Let $`V_{\rm full}`$ be the optimal discounted score given all observations and past actions, and $`V_{\rm bit}`$ the optimum with one bit of memory. For $`b=q(1-p)`$, $`x=\gamma(1-q)(1-p)`$ and discount $`0\le\gamma\lt 1`$, the gap is

```math
V_{\rm full}-V_{\rm bit}
=\left(1+\frac{\gamma b}{1-\gamma}\right)
\frac{x(1-x/3)}{3(1-x)(1-2x/3)}.
```

The one-bit class allows time-dependent randomized guesses and memory updates. A stationary deterministic controller attains the optimum. Clean odometry contracts the oscillation of the position-to-memory channel by a sharp factor of $`2/3`$.

## Proof of the gap

- **Compress the past into a conditional channel.** Fix the sequence of sensor types and erasure flags, leaving the numerical readings random. The old position is uniform. Write $`a_i`$ for the conditional probability that the controller holds bit zero given old position $`i`$. At a clean odometry reading, the best possible guess has success $`(1+\max_i a_i-\min_i a_i)/3`$. This follows by choosing a maximum-likelihood old position separately for each bit and adding the observed increment.
- **Find the cost of propagating the bit.** For any two distinct new positions, subtract the two channel updates and sum over the three possible increments. The three shifted pairs run through all unordered pairs of old positions. Their absolute differences sum to $`2(\max a-\min a)`$, so one clean increment multiplies the channel oscillation by at most $`2/3`$. This bound allows a randomized memory update depending on the action.
- **Realize equality at every stage.** At a beacon write bit zero precisely when the reported position is zero. At clean increment $`d`$, guess $`d+z`$ modulo three for the old bit $`z`$, and flip the bit precisely when $`d\ne0`$. The success probability at the $`k`$th clean step after a beacon is then $`[1+(2/3)^{k-1}]/3`$. Full history recovers the position at each such step. After an erasure, the unobserved uniform increment makes the position uniform for both classes until the next beacon.
- **Sum over clean runs.** A run starts at the initial beacon or at a subsequent reliable beacon of probability $`b`$. Weighting the stage deficits by the probability of $`k`$ clean increments and by the discount produces the two geometric sums in the displayed formula. The full-history argument factors out the conditional action probabilities in the posterior, including the initial action.

## Formal verification

Lean proves both optima and their difference on the full parameter ranges $`p,q\in[0,1]`$ and $`0\le\gamma\lt 1`$, including the degenerate endpoints. The theorem in the note is stated on the source paper’s interior range for $`q,\gamma`$ and for $`p\lt 1`$. The result gives one point on the memory–performance curve. Other walk sizes and memory budgets require separate analysis.

[Exact gap for controllers with access to past actions](lean/ThreePositionMemory/PastActions.lean#L180) · [Sharp success at each clean step](lean/ThreePositionMemory/Attainment.lean#L187)

[Guide](GUIDE.pdf) · [Research note](three-position-memory.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ThreePositionMemory`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
