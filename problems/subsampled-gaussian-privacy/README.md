# Privacy curves of the subsampled Gaussian mechanism: one crossing and the order of remove and add

We prove two conjectures on the Poisson subsampled Gaussian mechanism exactly as their authors posed them, for the pairs of measures that the sources show to describe the mechanism: in one epoch of $`T\ge2`$ batches the privacy curves of deterministic and of Poisson batches cross at exactly one $`\varepsilon_*>0`$, and under $`k`$-fold composition the curve of the remove relation dominates the curve of the add relation for every sampling rate, noise level and $`\varepsilon\ge0`$. The first is Conjecture 4.3 of Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha and Zhang, who prove that the deterministic curve is above for small $`\varepsilon`$ and below for large $`\varepsilon`$ and conjecture that one threshold serves for both [Source paper, §4.2, Theorem 4.2 and Conjecture 4.3](https://arxiv.org/abs/2403.17673v2). The second is Conjecture 12 of Lebeda, Regehr, Kamath and Steinke [Source paper, Conjecture 12](https://arxiv.org/abs/2405.20769v2). The common tool is Ehrhard's concavity of the Gaussian quantile for sublevel sets of convex functions (Ehrhard's papers cited, not read, as reported by van Handel and by Fernández-Unzueta, Melbourne and Palafox-Castillo), which the Lean project proves from Mathlib by angle halving. No earlier answer to either conjecture was found in a search of 24 November 2026.

## Result

For probability measures $`P,Q`$ and $`\alpha\ge0`$ the hockey-stick divergence is $`D_\alpha(P\Vert Q)=\sup_E\{P(E)-\alpha Q(E)\}`$ over measurable sets; for $`P\ll Q`$ it equals $`\int(dP/dQ-\alpha)_+\,dQ`$. For $`\sigma>0`$, $`\gamma\in[0,1]`$ and $`k\ge1`$ put $`Q=\mathcal N(0,\sigma^2)`$, $`P_\gamma=(1-\gamma)\mathcal N(0,\sigma^2)+\gamma\mathcal N(1,\sigma^2)`$, write $`P^k`$ for the $`k`$-fold product, and

```math
\delta_D(\varepsilon)=\max\{D_{e^\varepsilon}(P_1\Vert Q),D_{e^\varepsilon}(Q\Vert P_1)\},\qquad
\delta_P(\varepsilon)=\max\{D_{e^\varepsilon}(P_{1/T}^T\Vert Q^T),D_{e^\varepsilon}(Q^T\Vert P_{1/T}^T)\},
```

```math
\delta^R(\varepsilon)=D_{e^\varepsilon}(P_\gamma^k\Vert Q^k),\qquad \delta^A(\varepsilon)=D_{e^\varepsilon}(Q^k\Vert P_\gamma^k),\qquad \delta^{A/R}=\max\{\delta^A,\delta^R\}.
```

**Theorem 1.** Let $`\sigma>0`$ and let $`T\ge2`$ be an integer. There is $`\varepsilon_*>0`$ with $`\delta_D(\varepsilon)>\delta_P(\varepsilon)`$ for $`0\le\varepsilon<\varepsilon_*`$, $`\delta_D(\varepsilon_*)=\delta_P(\varepsilon_*)`$, and $`\delta_D(\varepsilon)<\delta_P(\varepsilon)`$ for $`\varepsilon>\varepsilon_*`$. So Conjecture 4.3 holds for the pairs, with $`\varepsilon_0=\varepsilon_1=\varepsilon_*`$, and $`\delta_D=\delta_P`$ at exactly one point of $`[0,\infty)`$. For $`T=1`$ the two curves coincide.

**Theorem 2.** Let $`\sigma>0`$, $`k\ge1`$, $`\gamma\in[0,1]`$ and $`\varepsilon\ge0`$. Then $`\delta^A(\varepsilon)\le\delta^R(\varepsilon)`$, so $`\delta^{A/R}(\varepsilon)=\delta^R(\varepsilon)\ge\delta^A(\varepsilon)`$.

**Theorem 3 (Ehrhard).** Let $`f:\mathbb R^k\to\mathbb R`$ be convex and Borel measurable and $`F(s)=\gamma_k(f\le s)`$ for the standard Gaussian measure $`\gamma_k`$. If $`\Phi(u)\le F(s)`$, $`\Phi(v)\le F(t)`$ and $`0\le p\le1`$, then $`\Phi((1-p)u+pv)\le F((1-p)s+pt)`$. This applies to $`f(x)=\sum_ig_i(x_i)`$ with arbitrary convex $`g_i`$.

In the sources the curve of a tightly dominating pair is the maximum of the two divergences; $`(P_1,Q)`$ and $`(P_{1/T}^T,Q^T)`$ are such pairs for deterministic and Poisson batches, and $`\delta^R,\delta^A,\delta^{A/R}`$ are the curves of the composed Poisson subsampled mechanism under the remove, add and add/remove relations. Nothing is claimed about the value of $`\varepsilon_*`$ or about sampling rates other than $`1/T`$ in Theorem 1.

## How the proof works

- **A dictionary (Lemma 9).** Rescale by $`\sigma`$, put $`b=1/\sigma`$, $`Y_a(z)=e^{az-a^2/2}`$ on the standard Gaussian line and $`X(x)=\prod_{i\le k}(1-\gamma+\gamma Y_b(x_i))`$, the likelihood ratio of $`P_\gamma^k`$ to $`Q^k`$. With $`s=e^\varepsilon`$, $`\delta^R=\mathbb E(X-s)_+`$, $`\delta^A=\mathbb E(1-sX)_+`$, $`\delta_D=\mathbb E(Y_b-s)_+`$, and the identity $`(1-y)_+=(y-1)_++1-y`$ with $`\mathbb EX=1`$ turns $`\delta^A`$ into the same expected excess at $`1/s`$. Both comparisons become sign questions for $`\Delta_a(s)=\mathbb E(X-s)_+-\mathbb E(Y_a-s)_+`$, whose derivative is minus $`D_a(t)=\Pr(X>t)-\Pr(Y_a>t)`$.
- **Signs (Lemma 10).** $`D_a>0`$ on $`(0,(1-\gamma)^k)`$ because $`X\ge(1-\gamma)^k`$. The key fact is that the set where $`D_a<0`$ is an interval: $`\log X=\sum_i\ell(x_i)`$ with $`\ell=\log(1-\gamma+\gamma Y_b)`$ convex, so Theorem 3 makes the Gaussian quantile of $`\Pr(\log X\le\rho)`$ concave in $`\rho`$, while that of $`\Pr(\log Y_a\le\rho)`$ is affine.
- **Crossing (Lemma 11) and the two ends (Lemma 13).** If $`\Delta(0)=0`$, $`\Delta\to0`$ at infinity, $`\Delta'=-D`$ and $`\{D<0\}`$ is an interval, then $`\Delta`$ stays nonnegative once it is nonnegative at some $`u>0`$, and if also $`D>0`$ near infinity, $`\Delta`$ is negative up to one point and positive after it. For $`T\ge2`$ the strict inequality $`\mathbb E(X-1)_+<k\gamma\,\mathbb E(Y_b-1)_+`$ at $`\varepsilon=0`$ and the tail comparison of slopes $`1/(b\sqrt k)<1/b`$ give exactly one crossing, which is Theorem 1.
- **Implied volatility (Lemma 12).** For Theorem 2 choose $`a>0`$ with $`\mathbb E(1-sY_a)_+=\delta^A(\varepsilon)`$; then $`\Delta_a(1/s)=0`$, and the crossing lemma at $`1/s\le s`$ gives $`\Delta_a(s)\ge0`$, that is $`\delta^R(\varepsilon)\ge\delta^A(\varepsilon)`$. The ends $`\gamma=0`$ and $`\gamma=1`$ follow by symmetry.
- **Ehrhard by angle halving (Lemmas 4 to 6, Propositions 7 and 8).** A three-point inequality, from the Mills bound $`t\varphi(t)\le(1+t^2)\Phi(-t)`$ and Cauchy–Schwarz, gives the one-dimensional interval form. Symmetrizing in one coordinate and rotating by $`\pi/4`$, then by halved angles, makes a convex descending set of slope $`\tan(\pi/2^{n+2})`$ with the same Gaussian section measures; letting the slope tend to $`0`$ gives the planar statement, and Fubini and induction give all dimensions.

For example, for $`T=2`$ and $`\sigma=1`$, substituting $`\gamma=\tfrac12`$, $`k=2`$, $`b=1`$: $`X=(\tfrac12+\tfrac12e^{x_1-1/2})(\tfrac12+\tfrac12e^{x_2-1/2})\ge\tfrac14`$, so $`D_1>0`$ on $`(0,\tfrac14)`$, and since $`k\gamma=1`$, Lemma 13(a) reads $`\delta^R(0)<\delta_D(0)`$: the Poisson curve starts below the deterministic one.

## Formal verification

Lean proves Theorems 1, 2 and 3 and all lemmas and propositions; Ehrhard's theorem is proved there from Mathlib and is not assumed. The theorems are about the pairs of measures. The passage from the mechanisms to the pairs (tightly dominating pairs under zero-out adjacency, dominating pairs for Poisson subsampling, composition) is a theorem of the sources and is not formalized: Chua et al. give the pairs for deterministic and Poisson batches, and Lebeda et al. give the dominating pairs and attribute the steps on subsampling and composition to Zhu, Dong and Wang. Ehrhard's inequality for convex sets, its extensions by Latała and Borell, and symmetrization in Gauss space due to Ehrhard are cited, not read, as reported by van Handel and by Fernández-Unzueta, Melbourne and Palafox-Castillo; the statement for sublevel sets of convex functions is Lemma 3.1 of the latter, attributed there to Ehrhard; the angle-halving proof is ours. Other Lean proofs of Ehrhard-type statements exist in the EhrhardGaussian and GaussianPropeller developments; no code from them is used. Reading of the source: one lemma of the note plays the part of the two ends of Theorem 4.2 of Chua et al. Argued in the note: for $`k=1`$ Theorem 2 also follows from Proposition 30 of Zhu, Dong and Wang; this case also has its own Lean proof. Shuffling, the substitution relation and random allocation are separate conjectures of the sources and are not treated.

[Theorem 1: exactly one crossing](lean/SubsampledGaussian/Main.lean#L13 "SubsampledGaussian.main_crossing") · [Theorem 2: remove dominates add](lean/SubsampledGaussian/Main.lean#L17 "SubsampledGaussian.main_addRemove") · [The crossing point is unique on the half-line](lean/SubsampledGaussian/Main.lean#L26 "SubsampledGaussian.existsUnique_crossing") · [Theorem 3: Ehrhard for sublevel sets of convex functions](lean/Ehrhard/Multi.lean#L91 "Ehrhard.ehrhard_sublevel")

[Guide](GUIDE.pdf) · [Research note](subsampled-gaussian-privacy.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SubsampledGaussian`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
