# Shortest token-sliding routes on complete half-graphs

Ismaili Alaoui asks whether shortest token-sliding sequences on threshold signed graphs can be computed in polynomial time. We give a polynomial-time algorithm that finds an exact shortest route for arbitrary equal-size independent sets on a complete half-graph. We also strengthen the fixed-token reduction to preserve distances. [Source paper, Lemma 8 and §5](https://arxiv.org/abs/2607.10629v2)

## Result

The complete half-graph $`H_n`$ has vertices $`a_1,\ldots,a_n`$ and $`b_1,\ldots,b_n`$, with an edge $`a_i b_j`$ exactly when $`i+j\ge n+1`$. Given two independent sets of size $`k`$, the construction returns a shortest sequence of moves, each sliding one token along an edge while preserving independence.

Order the occupied coordinates and record how many tokens lie on the left side. Each slide changes this count by one. The endpoints determine interval constraints on walks of the count in $`\{0,\ldots,k\}`$. A shortest walk satisfying these constraints lifts to a route of the same length between the original sets. A direct implementation takes $`O(nk^2+k^2+1)`$ elementary operations after sorting the endpoint coordinates.

## How a shortest route is recovered

- **Represent a state.** Use coordinate $`i`$ at $`a_i`$ and $`n+1-j`$ at $`b_j`$. The left tokens precede all right tokens in coordinate order. After subtracting the rank of each token from its coordinate, one obtains a nondecreasing vector in $`[0,n-k]`$. An upward crossing of split edge $`i`$ permits its coordinate to increase, and a downward crossing permits it to decrease. A fixed-coordinate crossing is also a legal slide.
- **Read interval demands from the endpoints.** At every integer level $`c`$, consecutive coordinates that must rise across $`c`$ require upward crossings in reverse index order. Falling coordinates require downward crossings in forward order. To see necessity, clamp each coordinate of a legal route to its endpoint interval and follow its first attainment of $`c`$. For sufficiency, at each demanded crossing move the coordinate as far toward its target as its neighbor permits. The crossing order guarantees that every required level is attained.
- **Optimize on the split line.** Cut the interval of visited split vertices into blocks of like-oriented demands. Inside one block, the initial split, final split and interior demands give lower bounds on the number of crossings of each edge. An ascent, a descent with selected backtracks, and a final ascent attain those counts. Gluing the block walks at their shared boundaries preserves all demands and adds their lengths.

For example, in $`H_5`$ take all-right coordinates $`(1,2,4)`$ and all-left coordinates $`(2,4,5)`$. The two overlapping demands $`[1,2]`$ and $`[2,3]`$ have an optimal split walk $`0,1,2,3,2,1,0,1,2,3`$ of length nine. Replacing them by their union would give eleven. This is why the algorithm retains the separate interval constraints.

## Formal verification

Lean proves the distance characterization, the existence of a shortest lifted route and the worked example. It also verifies examples on $`H_{2k}`$ with a target at distance $`k`$ and at least $`2^k-1`$ configurations strictly closer. The operation count after sorting is the written algorithm analysis.

[Shortest interval walk for the given half-graph endpoints](lean/TokenSlidingDistances/Shortest/CompleteHalfGraphShortest.lean#L31) · [Nine-slide example](lean/TokenSlidingDistances/ExampleH5.lean#L134)

[Guide](GUIDE.pdf) · [Research note](token-sliding-distances.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TokenSlidingDistances`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake build
```
