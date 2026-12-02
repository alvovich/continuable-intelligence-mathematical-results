# Continuable Intelligence: Mathematical Results

[![Lean checked](https://github.com/alvovich/continuable-intelligence-mathematical-results/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/alvovich/continuable-intelligence-mathematical-results/actions/workflows/lean.yml)

**SOTA PROJECT**

We assembled and reviewed **45 mathematical results** in a single 24-hour research session with Continuable Intelligence, starting from questions in the research literature. Each result has a guide, research note and standalone Lean project. We aim to publish new results weekly.

[Browse the catalogue](#catalogue) · [Verify a result in Lean](#verify-a-result) · [Cite a result](#citing-a-result)

## Selected results

- [**Unitary dilations**](problems/unitary-evolution-dilations/). On a compact time interval, a jointly strongly continuous contractive Hilbert evolution admits a strongly continuous unitary dilation with a fixed isometric embedding exactly when its final-time adjoint slices are strongly continuous. The proof constructs the dilation from a positive kernel, and a translation-and-projection example exhibits the obstruction.
- [**Token sliding**](problems/token-sliding-distances/). The shortest-route algorithm for complete half-graphs turns the endpoint data into interval demands on a line. The research note also constructs targets at distance $`k`$ with at least $`2^k-1`$ configurations strictly closer, exhibiting the cost of enumerating configurations by distance.
- [**Gaussian Wigner tuples**](problems/wigner-dilation-bounds/). The commuting dilation constants of half-scaled normalized GUE tuples have almost-sure lower limit at least $`\sqrt d/4`$. For fixed arity $`d\ge17`$, this yields a positive directed gap in the supremum over matrix levels, alongside Hausdorff convergence at every fixed level.

## Catalogue

Each entry describes what the investigation established. Open any result for the original question, the proof idea and links to the guide, research note and Lean declarations.

### Operator theory, evolution equations and quantum dynamics

- **[A continuous path of passive projections with divergent products](problems/passive-projection-products/)**\
  A norm-continuous path of passive rank-one projections in $`\mathbb C^2`$ refutes Dahya’s monitoring convergence question for identity evolution. Every finite partition admits refinements driving the projected vector arbitrarily close to either the final unit vector or zero.
- **[A criterion for unitary dilation of contractive evolution families](problems/unitary-evolution-dilations/)**\
  For a jointly strongly continuous contractive Hilbert evolution on a compact interval, strong continuity of every final-time adjoint slice is equivalent to a strongly continuous unitary dilation with a fixed isometric embedding. Translations and a projection give an explicit obstruction, and a finite-dimensional dilation exists exactly for finite-dimensional sources with unitary transitions.
- **[Approximate invertible dilations of contractive Hilbert evolution families](problems/evolution-dilations/)**\
  Every jointly strongly continuous contractive Hilbert evolution on a compact interval has uniform strong approximate invertible dilations on a single Hilbert space. A path space gives an exact factorization, and an explicit evolution excludes exact factorization through any reflexive space with strongly continuous factors.
- **[Commuting dilation bounds for Gaussian random matrix tuples](problems/wigner-dilation-bounds/)**\
  For fixed $`d\ge17`$, half-scaled normalized GUE tuples have an almost-sure dilation lower limit of at least $`\sqrt d/4\gt1`$, ruling out convergence to the semicircular value one. For the supremum over matrix levels, the limit inferior of the directed gap from their matrix ranges to the semicircular range is at least $`(\sqrt d/4-1)/\sqrt d`$.
- **[Minimum loop length for prescribed unitary holonomy](problems/isoholonomic-exact-minimum/)**\
  Cyclic grouping of sorted eigenphases gives the attained minimum squared horizontal-loop length for a prescribed gate in every positive codimension. The correction to Sönnerborn’s bound is positive when codimension is below the number of nonidentity eigenphases counted with multiplicity, and for $`-I_2`$ in $`\mathbb C^3`$ the formula gives $`3\pi^2`$ in place of the bound $`2\pi^2`$.
- **[Nonconvergence of frozen semigroup products](problems/frozen-semigroup-products/)**\
  A continuously parameterized commuting family of contraction semigroups gives a counterexample to Dahya’s compact-open strong convergence question. For either endpoint sampling rule and every cofinal partition system, the frozen products converge in norm to zero off the time diagonal and equal the identity on it.

### Moment problems and real algebraic geometry

- **[Atomic dual certificates for ternary sextics](problems/atomic-dual-ternary-sextics/)**\
  Six equations describe the level-four locus for ternary sextics, and at most 46 atoms on it suffice to certify dual membership. An explicit rational nine-atom certificate evaluates negatively on the Motzkin sextic, excluding representation by a positive measure on the original sphere.
- **[Closure of exact atomic masses](problems/exact-mass-closure/)**\
  A compact $`2\times2`$ matrix moment problem has an explicit set of attainable masses at zero whose closure adds a half-open boundary segment. Two convex fibers describe the attainable masses and their closure for a represented moment functional on a finite-dimensional space of continuous matrix tests with a uniformly positive test and positive normalization.
- **[Common compact support for local operator moments](problems/common-compact-support/)**\
  For a sequence of bounded self-adjoint operators with a scalar moment representation at every vector, compact supports on a nonmeagre set of vectors force every scalar representing measure into one common compact interval. In separable Hilbert spaces this gives the compactly supported operator-valued representing measure asked for by Curto and coauthors.
- **[Order convexity of exact atomic masses in a two-site moment problem](problems/order-convexity-of-exact-masses/)**\
  For a two-site matrix moment problem with positive trace budget $`T`$ and one indefinite Hermitian test $`H`$, the spectral interval $`T\lambda_{\min}(H)\lt c\lt T\lambda_{\max}(H)`$ gives exactly the data for which order convexity fails. Every interior datum admits a forbidden rank-one increment, and real-algebraic decision procedures extend the analysis to finite-site test systems.
- **[Sparse homogeneous moment extensions](problems/sparse-moment-extensions/)**\
  At the ternary-octic cutoff seven, an explicit rational functional admits an intermediate-dual extension and excludes representation by a positive measure. A ternary-sextic example puts a common boundary point outside both restriction images, which have equal closures.

### Optimal recovery, approximation and numerical linear algebra

- **[A scalar target and the S-procedure](problems/scalar-target-sdp/)**\
  Every optimizer of the Foucart–Liao SDP selects a value below the scalar Chebyshev center $`1/2`$ in a real planar example. The worst-case error exceeds the optimal radius $`9/2`$, and the SDP value strictly exceeds its square.
- **[Best two-column Nyström approximation for a double spectrum](problems/volume-sampling-gap/)**\
  For real symmetric positive-definite $`4\times4`$ matrices with spectrum $`(a,a,b,b)`$ and $`0\lt a\lt b`$, an explicit orientation attains the worst best-pair Nyström error, which is strictly below the volume-sampling mean. At spectrum $`(1/3,1/3,1,1)`$ the respective errors are $`2(3+\sqrt3)/9`$ and $`12/11`$.
- **[Location of a Chebyshev center for an oblique projection](problems/chebyshev-center-location/)**\
  An oblique model projection can force every Chebyshev center outside the proposed subspace even with orthonormal observation rows. In an explicit three-dimensional example, one fixed shift improves the squared worst-case error of every center candidate in the subspace by more than $`1/256`$ throughout a data disc.
- **[Rank-one approximation of a two-letter word Hankel operator](problems/word-hankel-rank-one/)**\
  A two-letter weighted automaton has attained one-state error $`\sqrt2`$ in the full word Hankel norm, versus unrestricted rank-one error $`1`$. An optimal Hankel series is concentrated at the empty word, and the full operator has positive singular values $`2,1,1,1`$.
- **[Recovery at arbitrarily small positive noise](problems/small-noise-recovery/)**\
  A fixed four-dimensional model violates the Foucart–Liao sufficient condition at every $`\ell_1`$ noise radius $`\eta\in(0,1)`$. A linear decoder reaches the all-decoder minimax squared error $`1+\eta^2/2`$, compared with $`1+5\eta^2/4`$ for the selected decoder.
- **[The affine gap for recovery from coupled point samples](problems/affine-recovery-gap/)**\
  For coupled point sampling with $`\ell_1`$ loss, the affine-to-unrestricted error ratio can grow at least as $`\sqrt{N/24}`$, matching Foucart’s upper order. The lower bound also holds for nonnegative components whose pointwise sum is one.
- **[The sharp factor for the SDP regularizer](problems/sharp-sdp-regularizer/)**\
  For finite-dimensional real recovery with a trivial common kernel, every attained Foucart–Liao SDP optimum gives an error at most twice the minimax radius. Scalar instances approach that factor, and a planar example has a finite infimum with no optimizing weights.

### Control, realization and filtering

- **[Exact state dimensions for a switched system with fixed switching times](problems/fixed-signal-realization/)**\
  For every positive dwell tuple in Hossain and Trenn’s Example 19, the exact middle dimension is two if $`\cos\tau\ne0`$ and one if $`\cos\tau=0`$, while the algorithm retains three. Explicit realizations and matching rank bounds refute the conjecture of almost-everywhere minimality in the fixed-signal model.
- **[Exact subspace tracking and estimation error in a low-rank Kalman–Bucy filter](problems/low-rank-kalman-bucy/)**\
  In a three-dimensional periodic plant, a rank-one Oja filter tracks the dominant line exactly, and the norm of its actual error covariance is at least $`e^{2t}`$ while its lifted covariance stays bounded. A finite-horizon certificate bounds the covariance excess when the gain’s transition decays and a Riccati residual test holds.
- **[Finite-amplitude output reachability on a fixed quantum-control grid](problems/cell-gramian-output-control/)**\
  A positive-definite cell Gramian certifies exact reachability of an explicit nonlinear output ball with bounded controls on a fixed quantum-control grid. A three-qubit construction shows that the two highest-ranked channels leave one observable invariant at every amplitude.
- **[Minimum positive realization order at quarter-turn poles](problems/positive-realization-order/)**\
  At the quarter-turn spectral boundary $`r^2=1/3`$, three explicit inequalities in the initial Markov parameters decide whether three positive states suffice. With the poles fixed, changing the numerator amplitude across $`2/9`$ raises the minimum realization order from three to four in an explicit family.
- **[Positive reachable reduction for continuous-time Metzler systems](problems/metzler-reachable-reduction/)**\
  A scalar shift extends the row-selection criterion for exact positive reachable reduction to every finite-dimensional Metzler generator. The reduction preserves positivity under perturbations that keep the full model positive, and an arbitrarily small perturbation can introduce a double transfer pole that forces an additional state even after refitting.
- **[Positive reduction with a prescribed unobservable kernel](problems/prescribed-unobservable-kernel/)**\
  A linear feasibility test decides whether a nonnegative reduction can have kernel exactly equal to the unobservable space. A five-state example admits a positive three-state realization and rules out a three-state reduction by positive factors, even after positive reachable reduction to four states.
- **[Sharp polynomial degree for positive adiabatic reductions](problems/positive-polynomial-adiabatic-reductions/)**\
  An analytic reduction satisfying the adiabatic equations through order $`p`$ with a CPTP injection and a generator of a CPTP semigroup has a polynomial representative of degree at most $`p+1`$ preserving those conditions and the prescribed coefficients. A reset Lindbladian attains that degree threshold for every $`p\ge1`$.
- **[Tracking a moving dominant subspace by Oja’s flow](problems/oja-subspace-tracking/)**\
  With explicit gap, frame-motion and initialization bounds, Oja’s flow tracks the dominant subspace uniformly in time with a varying eigenframe Gram matrix. A persistent graph coordinate gives a decaying transient and an explicit $`O(\varepsilon)`$ upper bound on the limiting superior of the largest principal-angle sine for fixed frame data.

### Games, decisions and memory

- **[A common clock policy for two horizons in the Big Match](problems/big-match-two-horizons/)**\
  The optimal common clock policy for two Big Match horizons has iterated limiting loss $`(3-\sqrt5)/2`$ when the longer horizon tends to infinity first. For horizons one and $`M`$, the exact common guarantee is $`-(M-1)/(3M+1)`$ even among full-history policies, and a clock policy attains it.
- **[Chromatic memory bounds for restricted-observation tree games](problems/chromatic-memory-borel-games/)**\
  Masking the input in a two-priority copying game makes the exact memory requirement equal to the chromatic number of a confusion graph. Every finite nonempty simple graph occurs with at most two compatible symbols per observation, and revealing the full address yields a positional strategy in the constructed arena.
- **[Finite-horizon bounds for the competitive spectral radius](problems/dominated-competitive-spectral-radius/)**\
  Joint 1-domination of round products of two compact sets of invertible matrices makes the two-player log growth rate locally Lipschitz in both sets. A common dominance neighborhood gives a certified enclosure of width $`c/n`$ from a game of horizon $`n`$.
- **[Guarded forest certificates for limit-sure reachability](problems/guarded-forest-certificates/)**\
  For a fixed memory update and action support, the forest coefficients yield an explicit failure bound $`C\varepsilon^\Delta`$ when the forest-cost gap is at least $`\Delta`$. A guarded Farkas certificate transfers rejection of a branch when the changed graph still supplies the required forest witnesses for its weighted rows.
- **[Nearest-neighbor projection for the competitive spectral radius](problems/projected-competitive-spectral-radius/)**\
  Nearest-grid rounding on a Hilbert-distance mesh of radius $`h`$ gives a certified error after $`n`$ rounds of at most $`h+\mathop{\mathrm{diam}}\nolimits_{\mathrm{Hil}}(X)/n`$ for the original log growth rate. A positive two-dimensional matrix game produces different projected slopes from different starting points on arbitrarily fine grids.
- **[Reachable predecessors for progress consistency](problems/reachable-predecessors/)**\
  In a totally ordered reachable fiber with $`k\ge1`$ nonaccepting states, the predecessor test reduces progress-consistency checks for a given memory table from $`k(k-1)/2`$ to $`k-1`$. Finite product reachability returns a losing lasso when the test fails, and a quotient handles repeated residual languages.
- **[The exact cost of one-bit memory in three-position tracking](problems/three-position-memory/)**\
  In the three-position beacon–odometry model with hidden rewards and erasures, a stationary deterministic controller attains the exact optimal discounted value among one-bit controllers. A sharp $`2/3`$ contraction per clean odometry step gives a closed-form value loss and quantifies the gap beyond the counting bound.
- **[The regret cost of Lipschitz posterior responses](problems/posterior-compression-regret/)**\
  In Tang and coauthors’ signaling game, posterior-only responses can approach zero regret. A finite Lipschitz bound $`L`$ forces positive worst unilateral regret against full-history deviations, and the infimum is asymptotic to $`3c(1/3-c)/L`$ as $`L`$ grows, for $`0\lt c\lt 1/3`$.

### Combinatorics, graph reconfiguration and polytopes

- **[A Hamilton cycle for PSD zero forcing on the gem](problems/psd-tar-hamilton-cycle/)**\
  The five-vertex gem answers the existence question of Curtis, Flagg and Hogben with a Hamilton cycle through all 22 PSD forcing sets. Six minimal pairs generate the family, and a parity argument rules out Hamilton cycles under size caps two, three and four.
- **[A linear vertex kernel preserving vertex-cover reconfiguration distance](problems/vertex-cover-reconfiguration-kernel/)**\
  A matching reduces two size-$`k`$ vertex covers to an induced instance on at most $`2k`$ vertices while preserving exact token-jumping distance. The same reduction preserves token addition and removal distances after a computable capacity shift, including unequal-size endpoints for that move rule.
- **[Binary tree minors and reconfiguration buffers in symmetric bipartite doubles](problems/binary-tree-minors-in-bipartite-doubles/)**\
  If the generating symmetric bipartite doubles exclude a fixed $`t`$-vertex rooted binary tree as a bipartite topological double minor, every induced subgraph has a reconfiguration buffer bound of $`2t-3`$. Moving from one side of a double to the other takes exactly one plus the base graph’s pathwidth, with a sharp bound of $`t-1`$ under the exclusion.
- **[Counting maximal vicinal prefixes for token jumping](problems/vicinal-prefix-counting/)**\
  With a partition into $`d`$ vicinal chains, an $`n`$-vertex graph has at most $`d^d(n+1)^{\lfloor d/2\rfloor}`$ maximal independent-prefix vectors. Products of half-graphs attain the exponent for every even width within a single token-jumping component.
- **[Direct lifts of nowhere-zero flow moves](problems/direct-lifts-of-flow-moves/)**\
  Two binary feasibility tests decide whether a modular cycle move lifts to one integer cycle move on a finite loopless graph. For each $`k\ge6`$, a graph with $`4k+3`$ vertices realizes a modular edge whose two integer lift fibers are at distance two.
- **[Exact detours in token sliding on subdivided stars](problems/exact-detours/)**\
  In four-arm trees with $`r`$ tokens on the long arm, two specified $`k`$-path covers have net transport two and exact slide distance $`2r(k-\lfloor(k-1)/2\rfloor)+2`$. The distance grows linearly with tree size at fixed $`k`$, quantifying the cost of temporary displacements.
- **[Reconstruction from the power-domination TAR graph](problems/power-domination-reconstruction/)**\
  The power-domination TAR graph determines $`K_{s,t}`$ among graphs without isolated vertices exactly when neither part has size two, settling Bjorkman and coauthors’ conjecture. For parts of size at least three, equal labeled power-dominating seed families determine the bipartition up to swapping one vertex from each part when both parts have size three.
- **[Sharp sizes of coatom-fiber certificates in union-closed families](problems/coatom-fiber-certificates/)**\
  In coatom-fiber families with a core of size $`n`$, $`m\ge2`$ outside elements and prescribed block sizes $`1\le d_j\lt n`$, a local half-frequency obstruction exists exactly when $`\sum_j d_j\le n\lfloor(m-1)/2\rfloor`$. For a minimum block size $`1\le d\lt n/2`$, balanced cyclic blocks attain the minimum outside count $`2\lceil d/(n-2d)\rceil+1`$.
- **[Shortest exchanges between unions of arborescences](problems/arborescence-exchange-distances/)**\
  For unions of arborescences, shortest exchange distances add over strongly connected components. A parallel-arc compression makes a shortest route computable in polynomial time when component size is bounded, under either root convention.
- **[Shortest routes of at most two edges on bipartite independent-set polytopes](problems/two-moves-on-bipartite-polytopes/)**\
  For any finite simple bipartite graph, an adjacency-list algorithm decides whether the independent-set polytope distance is at most two and returns a shortest route on success. For incomparable flipped endpoints, monotone deletion finds the greatest common upper neighbor when one exists. The full algorithm takes $`O(n(n+m))`$ time, and comparable flipped endpoints take $`O(n+m)`$.
- **[Shortest token-sliding routes on complete half-graphs](problems/token-sliding-distances/)**\
  On complete half-graphs, interval demands give exact token-sliding distances and reconstruct a shortest route in $`O(nk^2+k^2+1)`$ operations after sorting. A separate family puts at least $`2^k-1`$ states strictly closer than a target at distance $`k`$, forcing full-state searches in distance order to visit them first.

## Verify a result

The Lean checked workflow builds every standalone project with its pinned dependencies. The 27 November 2026 verification built all 45 projects and audited their declarations. It found only `propext`, `Classical.choice` and `Quot.sound` across the collection. Each project's formalization notes map the mathematical claims to Lean declarations and identify arguments supplied in the paper or taken from the literature.

Install Git and set up Lean with Elan. The following commands build the token-sliding project using its pinned Lean 4.33.1 toolchain and mathlib revision. [Install Lean with Elan](https://lean-lang.org/install/)

```sh
git clone https://github.com/alvovich/continuable-intelligence-mathematical-results.git
cd continuable-intelligence-mathematical-results/problems/token-sliding-distances/lean
lake exe cache get
lake build
```

The cache command downloads precompiled mathlib files. To build another result, run the same Lake commands in its `lean/` directory.

## Citing a result

Cite the research note by SOTA PROJECT under its title and include the Git commit you checked. To point to a particular proof, follow the declaration link on the result page, then press `y` on GitHub to get a permalink for that revision. The guide gives the original paper and the location of the question there.
