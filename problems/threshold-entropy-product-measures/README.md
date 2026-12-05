# The Fourier entropy of threshold functions under product measures

We answer the question of Shmalo exactly as he posed it: one absolute constant $`C\le1300`$ satisfies $`\mathrm H^+_\mu(f)\le C\,(\mathrm I_\mu(f)-\mathrm{Var}_\mu(f))`$ for every weighted linear threshold function $`f`$, in any number of variables, and every product measure $`\mu`$ on the cube. Shmalo proves this inequality for symmetric thresholds under every product measure and for all linear threshold functions under the uniform measure, and asks "whether an absolute constant $`C`$ satisfies" it "for every weighted linear threshold function and every product measure" [Source paper, §9.2](https://arxiv.org/abs/2610.16069v1). The inequality for all Boolean functions is the conjecture FEI$`^+`$ of O'Donnell and Tan for product distributions, which this result does not touch. Notes in a repository of the author of the question already prove the bound with a constant depending on $`\delta`$ when all biases lie in $`[\delta,1-\delta]`$; the uniform constant was not found elsewhere in a search of 24 November 2026. For Boolean functions whose derivative in every direction takes values in $`\{0,1\}`$ or in $`\{0,-1\}`$ we also prove the inequality with a factor $`O(1+\log(1+n))`$.

## Result

Let $`y_1,\dots,y_n`$ be independent bits with $`\Pr(y_i=1)=q_i`$, $`0<q_i<1`$, and $`\mu`$ their joint law on $`\{0,1\}^n`$. With

```math
\sigma_i=2\sqrt{q_i(1-q_i)},\qquad \phi_i(b)=\frac{2b-1-(2q_i-1)}{\sigma_i},\qquad \hat f(S)=\mathbb E_\mu\Bigl[f\prod_{i\in S}\phi_i(y_i)\Bigr],
```

the total influence is $`\mathrm I_\mu(f)=\sum_S|S|\hat f(S)^2`$, the variance $`\mathrm{Var}_\mu(f)=\mathbb E f^2-(\mathbb Ef)^2`$, and

```math
\mathrm H^+_\mu(f)=\sum_{S\ne\varnothing}\hat f(S)^2\log_2\frac{\sigma_S^2}{\hat f(S)^2},\qquad \sigma_S^2=\prod_{i\in S}4q_i(1-q_i),
```

with terms where $`\hat f(S)=0`$ equal to zero. A linear threshold function is $`f(y)=\mathrm{sgn}(\sum_iw_ix_i-\theta)`$ with $`x_i=2y_i-1`$, real weights $`w_i`$ and threshold $`\theta`$, and $`\mathrm{sgn}(0)=1`$.

**Theorem 1.** There is a constant $`C\le1300`$ such that $`\mathrm H^+_\mu(f)\le C(\mathrm I_\mu(f)-\mathrm{Var}_\mu(f))`$ for every $`n`$, every linear threshold function $`f`$ of $`n`$ variables and every product measure $`\mu`$ as above.

The constant is explicit, $`C=2(2c_0+8+16\ln2+264\ln4+10)/\ln2\approx1294.6`$ with $`c_0=\frac12(e^4-1)`$, and is not optimised. Call $`f`$ pivotal in direction $`i`$ if $`g_i(y)=\frac12(f(y^{i\to1})-f(y^{i\to0}))`$ takes values only in $`\{0,s\}`$ for one $`s\in\{1,-1\}`$.

**Theorem 2.** If $`f:\{0,1\}^n\to\mathbb R`$ is pivotal in every direction, then

```math
\sum_{S\ne\varnothing}\hat f(S)^2\ln\frac{\sigma_S^2}{\hat f(S)^2}\le2\bigl(2c_0+8+16\ln2+8\ln(1+n)+10\bigr)\bigl(\mathrm I_\mu(f)-\mathrm{Var}_\mu(f)\bigr).
```

## How the proof works

- **Derivatives carry the coefficients (Lemma 4).** $`\hat f(S)=\sigma_i\hat g_i(S\setminus\{i\})`$ for $`i\in S`$, and $`J_i=\sum_{S\ni i,|S|\ge2}\hat f(S)^2=\sigma_i^2\mathrm{Var}(g_i)`$ with $`\sum_iJ_i\le2(\mathrm I_\mu-\mathrm{Var}_\mu)`$. For a pivotal direction, $`J_i=\sigma_i^2\rho_i(1-\rho_i)`$ with $`\rho_i=\mathbb Eg_i^2`$. A kernel identity (Lemma 3) writes $`\sum_S\hat f(S)^2\prod_{i\in S}\tau_i`$ as a quadratic form of a noise operator.
- **Reference weights (Lemmas 5 to 8).** Put $`W_i(b)=4(1-\Pr(y_i=b))`$, so that $`\Pr(y_i=b)W_i(b)=\sigma_i^2`$, and $`R_\vartheta(B,y)=\prod_{i\in B}\frac12\vartheta_iW_i(y_i)\,e^{-\sum_i\vartheta_iW_i(y_i)/2}`$. These weights sum to at most one over all sets $`B`$ at each point. Resampling the bits of $`B`$ bounds $`|\hat g(B)|`$ by the probability of the set where $`g`$ depends on $`B`$, times $`\prod_{i\in B}\sigma_i`$, and bounds the weight of that set from below, with a Markov-type step controlled by $`\mathbb Ee^{X_\vartheta}\le e^{c_0\sum\sigma_i^2\vartheta_i}`$.
- **The entropy bound (Proposition 9).** For $`f`$ pivotal in every direction, parameters $`\vartheta_{m,i}=(m/(m+\Lambda_i))^2`$ with $`\sum_i\sigma_i^2\vartheta_{m,i}\le m`$, and a rank estimate $`\sum_{S\ni i,|S|\ge2}\hat f(S)^2\ln(1+2\Lambda_i/|S|)\le RJ_i`$, the entropy is at most $`(2c_0+8+16\ln2+8R+10)\sum_iJ_i`$. Each set $`S`$ with $`|S|\ge2`$ is charged to the less probable of the events $`g_c\ne0`$ and $`g_c=0`$ for a direction $`c\in S`$; the singletons satisfy $`\rho_i^2\ln\rho_i^{-2}\le2\rho_i(1-\rho_i)`$.
- **Pivotal sets of thresholds are antichains (Lemmas 10 to 12).** A threshold function is pivotal in every direction. For direction $`i`$, let $`U_i`$ be the other indices with $`|w_j|\ge|w_i|`$. If the bits in a set $`G\subseteq U_i`$ are moved towards the signs of their weights, the weighted sum grows by at least $`2|w_i|`$, so two pivotal points cannot be comparable on $`G`$. Splitting each biased bit into a fair bit with probability $`\beta_j`$, Sperner's theorem gives the anticoncentration bound $`(\sum_j\beta_j)^{-1/2}`$, and the kernel identity turns it into a noise estimate for $`g_i`$.
- **The rank estimate (Lemma 13 and Proposition 14).** With $`\Lambda_i=\sigma_i^2+\sum_{j\in U_i}\sigma_j^2`$, inserting the indices in the order of decreasing $`|w_i|`$ gives $`\sum_i\sigma_i^2(m/(m+\Lambda_i))^2\le m`$, and the noise estimate at the scales $`a=2\Lambda_i4^{-j}`$ gives the rank estimate with $`R=33\ln4`$. Proposition 9 then gives Theorem 1. For Theorem 2, $`\Lambda_i=n`$ and $`R=\ln(1+n)`$.

For example, substituting into the definitions for the conjunction $`f=\mathrm{sgn}(x_1+x_2-1)`$ of two bits with bias $`q`$: $`\hat f(\{i\})=\sigma q`$, $`\hat f(\{1,2\})=\sigma^2/2`$, $`\mathrm I_\mu-\mathrm{Var}_\mu=\sigma^4/4`$, and the ratio $`\mathrm H^+_\mu/(\mathrm I_\mu-\mathrm{Var}_\mu)=2+4q\log_2(1/q)/(1-q)`$; it equals $`6`$ at $`q=\frac12`$, far below the constant of Theorem 1.

## Formal verification

Lean proves Theorems 1 and 2 and all lemmas and propositions of the note, for real weights and thresholds and every bias vector with $`0<q_i<1`$; the main theorem states the existence of the constant, and a separate theorem shows that the constant of the proof is at most $`1300`$. The remarks are outside Lean. From Shmalo's paper the note takes the normalization, the identities of the coefficients of $`f=2T-1`$ with the estimate of the singletons, the antichain property of pivotal sets and its use for a noise estimate (fair bits inside biased bits, Sperner's theorem), the deduction of a logarithmic rank estimate, and weights that decrease with the rank. Shmalo's repository notes on biased weighted thresholds contain the antichain bound under product measures, a rank estimate, an inequality of the form $`\ln2\cdot\mathrm H^+_\mu\le\mathrm{Var}_\mu\ln(1/\mathrm{Var}_\mu)+9.21\,\mathrm I_\mu`$ and the bound with a constant depending on $`\delta`$; a version of his manuscript in his repository of 22 November 2026 treats all functions of at most three variables and functions of degree at most two. What the note adds are the reference weights, which need no lower bound on the influences and no separate treatment of rare functions. The generalization of the entropy/influence conjecture to biased measures by Keller, Mossel and Schlank is cited from the abstract of their paper.

[Main theorem: an absolute constant for all thresholds and product measures](lean/ThresholdEntropy/Main.lean#L82 "ThresholdEntropy.main") · [The bound with the explicit constant](lean/ThresholdEntropy/Main.lean#L55 "ThresholdEntropy.hplus_le") · [The constant is at most 1300](lean/ThresholdEntropy/Extras.lean#L16 "ThresholdEntropy.entropyConst_le") · [Functions pivotal in every direction](lean/ThresholdEntropy/Extras.lean#L41 "ThresholdEntropy.entropy_le_log")

[Guide](GUIDE.pdf) · [Research note](threshold-entropy-product-measures.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ThresholdEntropy`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
