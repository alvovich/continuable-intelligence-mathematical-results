# No O'Shea–Zames–Falb multiplier for the plant of Kharitenko and Scherer at slope bound 2

We prove, in a precise form that we state, that the discrete-time plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ of Kharitenko and Scherer admits no O'Shea–Zames–Falb multiplier for nonlinearities with slope in $`[0,2]`$: no doubly hyperdominant Toeplitz multiplier $`M`$ satisfies $`\mathop{\mathrm{Re}}\nolimits \{M(e^{i\omega})(G_1(e^{i\omega})-\tfrac12)\}<0`$ for all $`\omega\in[0,2\pi]`$. Kharitenko and Scherer state without proof, on the evidence of a linear program with $`N=5`$, that no such multiplier exists for slope bounds $`\kappa>1.86`$, and they conjecture that the test is not exact for the original interconnection [Source paper, §4 and §6](https://arxiv.org/abs/2210.14992v1); we prove the case $`\kappa=2`$. The proof is an exact frequency certificate at $`2\pi/5`$ and $`4\pi/5`$ with the weights $`21/25`$ and $`4/25`$, checked in $`\mathbb{Q}(\sqrt{5})`$.

## Result

A real sequence $`(m_j)_{j\in\mathbb Z}`$ is doubly hyperdominant (Kharitenko and Scherer, §2.4) if $`m_j\le0`$ for $`j\ne0`$, the series $`\sum_jm_j`$ converges and $`\sum_jm_j\ge0`$; the Toeplitz multiplier $`(m_{i-j})`$ has the transfer function $`M(e^{i\omega})=\sum_jm_je^{-i\omega j}`$. The plant is in positive feedback with a nonlinearity whose slope lies in $`[0,\kappa]`$. The loop transform $`G\mapsto G-1/\kappa`$ (Kharitenko, §2.2) reduces this case to monotone nonlinearities, and the test for a plant $`G`$ at slope bound $`\kappa`$ is the frequency condition of Conjecture 1 of Su, Seiler, Carrasco and Khong for the plant $`G-1/\kappa`$:

```math
\exists\,m\ \text{doubly hyperdominant}:\qquad \mathop{\mathrm{Re}}\nolimits \Bigl\{M(e^{i\omega})\Bigl(G(e^{i\omega})-\frac1\kappa\Bigr)\Bigr\}<0\quad\text{for all }\omega\in[0,2\pi].
```

**Theorem 1.** Let $`G_1(z)=\dfrac{1.1z+0.6}{z^2+1.8z+0.9}`$. There is no real sequence $`(m_j)_{j\in\mathbb Z}`$ with $`m_j\le0`$ for $`j\ne0`$, $`\sum_jm_j`$ convergent and $`\sum_jm_j\ge0`$, such that

```math
\mathop{\mathrm{Re}}\nolimits \Bigl\{\Bigl(\sum_{j\in\mathbb Z}m_je^{-i\omega j}\Bigr)\Bigl(G_1(e^{i\omega})-\tfrac12\Bigr)\Bigr\}<0\qquad\text{for all }\omega\in[0,2\pi].
```

**Corollary 2.** In particular there are no such $`m`$ and $`\varepsilon>0`$ with $`\mathop{\mathrm{Re}}\nolimits \{M(e^{i\omega})(G_1(e^{i\omega})-\tfrac12)\}\le-\varepsilon`$ for all $`\omega\in[0,2\pi]`$.

The theorem depends on $`\kappa=2`$ and is not forced by the definitions: the zero plant passes the test at $`\kappa=2`$ with $`M=1`$, and $`G_1`$ passes it at $`\kappa=\tfrac1{100}`$ with $`M=1`$. The class contains every multiplier $`1-H`$ with $`h_0=0`$, $`h_j\ge0`$ and $`\sum_jh_j\le1`$. The denominator of $`G_1`$ does not vanish on the unit circle, since $`|e^{2i\omega}+1.8e^{i\omega}+0.9|^2=3.6(\cos\omega+0.95)^2+0.001`$. Su, Seiler, Carrasco and Khong (Definition 4) take multipliers with zero excess, $`\sum_jm_j=0`$; then $`M(e^{i0})=0`$ and the strict inequality fails at $`\omega=0`$ for every plant and every $`\kappa`$, so the class of Kharitenko and Scherer is used instead.

Theorem 1 concerns linear time-invariant multipliers only. As Su, Seiler, Carrasco and Khong describe a disproof of the necessity direction of their Conjecture 1 (the Carrasco conjecture), it also needs robust stability of the same loop, and that is not part of Theorem 1.

## How the proof works

For frequencies $`\omega_1,\dots,\omega_N`$ and weights $`\lambda_r`$ put $`\widetilde G(\omega)=G(e^{i\omega})-\tfrac1\kappa`$ and

```math
W(k)=\sum_{r=1}^N\lambda_r\mathop{\mathrm{Re}}\nolimits \bigl(\widetilde G(\omega_r)e^{-i\omega_rk}\bigr)\qquad(k\in\mathbb Z).
```

- **Duality.** Let $`\omega_r\in[0,2\pi]`$ and $`\lambda_r\ge0`$, not all zero, with $`W(0)\ge0`$ and $`W(k)\le W(0)`$ for all $`k`$. For a summable real $`m`$, $`\sum_km_kW(k)=\sum_r\lambda_r\mathop{\mathrm{Re}}\nolimits \{M(e^{i\omega_r})\widetilde G(\omega_r)\}`$. For $`k\ne0`$, $`m_k\le0`$ gives $`m_kW(k)\ge m_kW(0)`$, so the sum is at least $`(\sum_km_k)W(0)\ge0`$, while a multiplier passing the test makes it negative. This is the form of Theorem 4 and Proposition 1 of Zhang, Carrasco and Heath, in the sign of the positive-feedback test and with the unbiasedness condition of Kharitenko and Scherer (§5.2).
- **Values in $`\mathbb{Q}(\sqrt{5})`$.** With $`u=2\pi/5`$ and $`s=\sin u`$: $`\cos u=(\sqrt5-1)/4`$, $`s^2=(10+2\sqrt5)/16`$, and $`G_1(e^{iu})=P_1+iQ_1`$, $`G_1(e^{2iu})=P_2+iQ_2`$ with $`P_{1,2}=\tfrac{20449}{16564}\mp\tfrac{5233}{16564}\sqrt5`$, $`Q_1=(-\tfrac{6821}{4141}+\tfrac{2544}{4141}\sqrt5)s`$, $`Q_2=(-\tfrac{5899}{8282}-\tfrac{4277}{8282}\sqrt5)s`$. Each value is a polynomial identity in $`\sqrt5`$ and $`s`$ for numerator and denominator of $`G_1`$.
- **Period five.** Since $`5u=2\pi`$, $`3u=2\pi-2u`$ and $`4u=2\pi-u`$, the pair $`(\cos uk,\sin uk)`$ depends only on $`k\bmod5`$ and is one of $`(1,0)`$, $`(c,\pm s)`$, $`(2c^2-1,\pm2sc)`$ with $`c=\cos u`$.
- **The certificate.** Take $`\omega_1=u`$, $`\omega_2=2u`$, $`\lambda=(\tfrac{21}{25},\tfrac4{25})`$ and $`\kappa=2`$. Then $`W(k)=W(k\bmod5)`$, the terms in $`s`$ enter through $`s^2`$ only, $`W(0)=\tfrac{12167}{16564}-\tfrac{88961}{414100}\sqrt5>0`$, and for $`k\equiv1,2,3,4\pmod5`$

```math
W(0)-W(k)=\tfrac{64885}{33128}-\tfrac{85221}{165640}\sqrt5,\quad -\tfrac{8105}{33128}+\tfrac{112931}{828200}\sqrt5,\quad \tfrac{42775}{33128}-\tfrac{350897}{828200}\sqrt5,\quad \tfrac{22115}{33128}-\tfrac{225539}{828200}\sqrt5 ,
```

all positive by $`\tfrac{559}{250}\le\sqrt5\le\tfrac{22361}{10000}`$. Duality applies, and Theorem 1 follows.

Approximately $`W(0)=0.2542`$ and $`W(0)-W(k)=0.8082,\ 0.0602,\ 0.3438,\ 0.0586`$ for $`k=1,2,3,4`$; the narrowest margins are at $`k\equiv2`$ and $`k\equiv4`$. The frequencies $`2\pi/5`$ and $`4\pi/5`$ are fifth roots of unity, the $`N=5`$ of Kharitenko and Scherer. The weight $`21/25`$ was found as a rational value near the maximiser $`t\approx0.8394`$ of $`\min_{1\le k\le4}(W(0)-W(k))`$ over the weights $`(t,1-t)`$, a concave piecewise-affine function of $`t`$ maximised in floating point, and the closed forms were computed in rational arithmetic. Neither computation is part of the proof: every identity and inequality is checked by the Lean kernel.

## Formal verification

Lean proves Theorem 1, Corollary 2, the checks of the definitions above (the zero-excess failure, the two passing examples, the zero multiplier, the denominator, the multipliers $`1-H`$), the duality lemma, the values in $`\mathbb{Q}(\sqrt{5})`$, the period five and the certificate, including the closed forms of $`W(0)`$ and of the four differences $`W(0)-W(k)`$ and their signs. Multipliers are real sequences on $`\mathbb Z`$ with a summable series, and the transfer function is the complex sum $`\sum_jm_je^{-i\omega j}`$. The definitions of the weighted sums and the summation lemma are copied from our formalization on two frequencies that exclude a Zames–Falb multiplier, and the duality lemma adapts its soundness proof. Cited from the literature and outside the Lean project: the linear program of Kharitenko and Scherer, which gives no multiplier for $`\kappa>1.86`$ and $`N=5`$, with the Nyquist value $`\kappa=2.17`$; the bound $`\kappa\approx1.8408`$ that Kharitenko attributes to them; and Kharitenko's statement of robust stability of the loop of $`G_1`$ at $`\kappa=2`$ with a copositive full-block multiplier and rational certificates for $`N=4`$ (Example 2 and Appendix A of [arXiv:2607.23599](https://arxiv.org/abs/2607.23599v1)). That robust stability, joined with Theorem 1, is the next statement on the way to a negative answer for $`G_1`$. An exact certificate for the non-existence of a multiplier for $`G_1`$ at $`\kappa=2`$ was not found in searches of 3 and 4 December 2026.

[No multiplier for the plant at slope bound 2](lean/ZamesFalbDiscrete/Main.lean#L207 "ZamesFalbDiscrete.main") · [No multiplier with a margin](lean/ZamesFalbDiscrete/Extras.lean#L40 "ZamesFalbDiscrete.no_margin_multiplier") · [A frequency certificate excludes every multiplier of the class](lean/ZamesFalbDiscrete/Duality.lean#L43 "ZamesFalbDiscrete.not_ozfTest_of_certificate") · [The certificate: W(k) ≤ W(0) for every integer k](lean/ZamesFalbDiscrete/Main.lean#L74 "ZamesFalbDiscrete.cert_le")

[Guide](GUIDE.pdf) · [Research note](zames-falb-discrete-no-multiplier.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ZamesFalbDiscrete`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
