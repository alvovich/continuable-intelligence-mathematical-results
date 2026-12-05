# The worst-case error of one relatively inexact gradient step at the best stepsize

We answer the question of Vernimmen and Glineur on the worst-case error of one relatively inexact gradient step exactly as they posed it: for every relative error level $`0<\delta<1`$, the worst-case error $`d_0-\nabla f(x_0)`$ is not orthogonal to the true gradient $`\nabla f(x_0)`$ at the best stepsize, while it is orthogonal to the direction $`d_0`$ at the best stepsize and at no other stepsize in $`(0,2/(1+\delta))`$. Vernimmen and Glineur observed in PEP experiments that the worst-case error becomes orthogonal to the true gradient "precisely at the optimal (best) stepsize" and asked whether this always holds and how it depends on $`\delta`$ [Source paper, end of §2.4 and §4](https://arxiv.org/abs/2506.17145v2). The bivariate vector they display satisfies the second condition, not the first, and the theorem decides both; the best stepsize is the root of a cubic equation, and the worst case is unique up to scale.

## Result

Fix $`0<\delta<1`$ and $`L>0`$. An instance is a convex differentiable function $`f`$ on $`\mathbb R^n`$, $`n`$ arbitrary, with an $`L`$-Lipschitz gradient and a minimizer, a point $`x_0`$ and a direction $`d_0`$ with $`\|d_0-\nabla f(x_0)\|\le\delta\|\nabla f(x_0)\|`$; one step is $`x_1=x_0-(h/L)d_0`$. A number $`C`$ is valid at $`h`$ for the decrease criterion if $`\tfrac1L\|\nabla f(x_1)\|^2\le C\,(f(x_0)-f(x_1))`$ for all instances in all dimensions, and for the gap criterion if the same holds with $`f(x_0)-f_*`$, where $`f_*`$ is the minimal value. A stepsize $`h_*`$ is the unique best one for a criterion if there is a least valid number $`C_*`$ at $`h_*`$ and every number valid at any other $`h\ge0`$ is larger than $`C_*`$. A worst case at $`h`$ is an instance with $`\nabla f(x_1)\ne0`$ that gives equality in one of the criteria with its least valid number. Write $`g_0=\nabla f(x_0)`$, $`g_1=\nabla f(x_1)`$, $`d=d_0`$, $`e=d_0-\nabla f(x_0)`$ and $`c=1-\delta^2`$.

**Theorem.** Let $`0<\delta<1`$. The equation $`1-u=cu^2(1-cu)`$ has exactly one root $`u`$ in $`(0,1)`$. Put

```math
h_*=\frac{u\,(2-u-cu^2)}{1-cu^2}.
```

Then $`0<h_*<2/(1+\delta)`$, and for every $`L>0`$:

- (a) $`h_*`$ is the unique best stepsize for the decrease criterion and for the gap criterion;
- (b) for every $`0<h<2/(1+\delta)`$ some instance on $`\mathbb R^2`$ is a worst case at $`h`$ for both criteria;
- (c) for every $`0<h<2/(1+\delta)`$ and every worst case at $`h`$, $`\|e\|=\delta\|g_0\|`$, and $`\langle e,d\rangle`$ is negative, zero or positive according as $`h<h_*`$, $`h=h_*`$ or $`h>h_*`$;
- (d) every worst case at $`h_*`$ has $`\langle e,g_0\rangle=-\delta^2\|g_0\|^2\ne0`$;
- (e) for every $`0<h<2/(1+\delta)`$, the Gram matrices $`G,G'`$ of $`(g_0,g_1,d)`$ of two worst cases at $`h`$, in any dimensions, satisfy $`\|g_0'\|^2G=\|g_0\|^2G'`$.

So the condition written in the source, $`\langle d_0-\nabla f(x_0),\nabla f(x_0)\rangle=0`$, fails at the best stepsize for every $`\delta\in(0,1)`$ and every worst case, and $`\langle d_0-\nabla f(x_0),d_0\rangle=0`$ holds exactly at the best stepsize. The dependence on $`\delta`$ is $`\|e\|=\delta\|g_0\|`$ and $`\langle e,g_0\rangle=-\delta\|e\|\|g_0\|`$ at $`h_*`$, with the cubic equation for $`h_*`$. Equivalently, $`h=h_*`$ exactly when $`\delta^2=(1-\lambda)^2(1+\lambda)`$ and $`h=(1+2\lambda)/((1+\lambda)(1+\lambda-\lambda^2))`$ for some $`\lambda\in(0,1)`$.

## How the proof works

- **Three certificates.** With $`\Delta=L(f(x_0)-f(x_1))`$, the two-point inequalities of smooth convex functions and the error bound give three nonnegative quantities $`A`$, $`B`$, $`E`$. For small stepsizes $`\Delta-h(1-\delta)\|g_1\|^2`$, for large ones $`\Delta-\tfrac{1-\tau^2}{2\tau^2}\|g_1\|^2`$ with $`\tau=h(1+\delta)-1`$, and in the middle regime $`\Delta-\rho(u)\|g_1\|^2`$ at $`h=h(u)`$ are explicit nonnegative combinations of $`A`$, $`B`$, $`E`$ and squared norms. The outer multipliers are those of Vernimmen and Glineur; the middle certificate is Zhao's in another parameter, in which his cubic in $`z`$ becomes linear.
- **The gap criterion follows.** Since $`\tfrac12\|g_1\|^2\le L(f(x_1)-f_*)`$, a bound $`\rho\|g_1\|^2\le\Delta`$ gives $`(\rho+\tfrac12)\|g_1\|^2\le L(f(x_0)-f_*)`$, with equality inherited.
- **One extremal function.** $`f(a,b)=L(\tfrac12a^2+H(b))`$, with $`H`$ the Huber function ($`\tfrac12b^2`$ for $`b\le1`$, $`b-\tfrac12`$ for $`b\ge1`$), attains every bound with explicit $`x_0,d_0`$ in each regime, for every $`\delta`$ and $`h`$; so the least valid numbers are $`1/\rho`$ and $`1/(\rho+\tfrac12)`$.
- **Equality pins the worst case.** At equality every term of the certificate vanishes: $`\|e\|=\delta\|g_0\|`$ and $`g_1`$ is a fixed combination of $`g_0`$ and $`e`$. This fixes the Gram matrix up to scale, which is (e), and gives $`\langle e,d\rangle/\|g_0\|^2`$ equal to $`\delta^2-\delta<0`$, $`-cF(u)/(F(u)+1-u)`$, $`\delta^2+\delta>0`$ in the three regimes, with $`F(u)=1-u-cu^2(1-cu)`$.
- **The sign changes at the root.** $`F`$ is strictly decreasing and $`h(u)`$ strictly increasing on the middle regime, so the sign of $`\langle e,d\rangle`$ is that of $`h-h_*`$, which is (c). At $`h_*`$, $`\langle e,g_0\rangle=\langle e,d\rangle-\|e\|^2=-\delta^2\|g_0\|^2`$, and $`g_0\ne0`$ in a worst case, which is (d).
- **The best stepsize.** The explicit formula $`\rho(v)-\rho(u)=c(v-u)^2(1+cu+2cv)/(2(1-cu))`$ at the root $`v`$ of $`F`$, with monotonicity in the outer regimes, shows that $`\rho`$ has a strict maximum at $`h_*`$; one instance excludes $`h=0`$ and $`h\ge2/(1+\delta)`$. This is (a).

## Formal verification

Lean verifies the theorem with all its quantifiers: the uniqueness of the root, the bounds on $`h_*`$, the unique best stepsize for both criteria compared with every $`h\ge0`$, the worst cases on $`\mathbb R^2`$ for both criteria, the three-way sign of $`\langle e,d\rangle`$, the value $`\langle e,g_0\rangle=-\delta^2\|g_0\|^2\ne0`$ at $`h_*`$ and the uniqueness of the Gram matrix up to scale. It also verifies every lemma and proposition of the note: the displayed vector of the source, the three certificates with their equality cases, the relation to Zhao's parameter, the extremal function, the parametrization by $`\lambda`$, and its identity with the formula $`t^2(2-t)/(-t^2+3t-1)`$, $`(2t-1)^2=\delta^2t^3`$, at $`t=1/(1+\lambda)`$. From the literature, read in the sources: the rates and upper bounds of the three regimes and the univariate worst cases of the outer regimes (Vernimmen and Glineur, Theorems 2.3 and 2.4), the proof of their Conjecture 2.6 on the tightness of the middle regime and the extremal function of the sum of a quadratic and a Huber function (J. Zhao, [arXiv:2610.00156](https://arxiv.org/abs/2610.00156v1)), and the formula and uniqueness of the best stepsize for the gap criterion, read in the code archive of M. M. Hassan (Zenodo, doi:10.5281/zenodo.23539836), whose article was not read. The remark that the admissibility of the step vector at larger stepsizes explains why $`d`$, and not $`\nabla f(x_0)`$, appears in (c) is argued in the note and is not used in the proof.

[Main theorem: best stepsize, worst cases and the orthogonality to the direction](lean/InexactGradient/Main.lean#L206 "InexactGradient.main") · [The middle-regime certificate](lean/InexactGradient/Certificates.lean#L174 "InexactGradient.middle_bound") · [The Huber model attains the bounds](lean/InexactGradient/Extras.lean#L94 "InexactGradient.model_worst") · [The parametrization of the best stepsize](lean/InexactGradient/Sanity.lean#L63 "InexactGradient.isCubicStep_iff_param")

[Guide](GUIDE.pdf) · [Research note](inexact-gradient-worst-case.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `InexactGradient`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
