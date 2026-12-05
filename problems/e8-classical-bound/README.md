# The classical bound of the E8 Bell matrix

We determine the classical bound of the $`120\times120`$ Bell matrix of the root system $`E_8`$ exactly as Marton, Diviánszky, Bene and Vértesi posed the question: for the Gram matrix $`P`$ of the $`120`$ lines of $`E_8`$, the largest value of $`\sum_{l,m}(P-\frac{13}6I)_{lm}a_lb_m`$ over signs is $`3052/3`$, so the integer matrix $`U_{120}=6P-13I`$ has $`L_1(U_{120})=6104`$. They write: "A concrete open problem is to determine the exact classical bound $`L_1(U_{120})`$ of the $`120\times120`$ Bell matrix based on the $`E_8`$ root system", and "An exact evaluation would determine whether this matrix certifies the conjectured lower bound above", namely $`K_G(8)\ge165/109`$ [Source paper, Section 5](https://arxiv.org/abs/2611.22893v1). The matrix and its heuristic ratio $`165/109`$ are from [Table I of Designolle, Vértesi and Pokutta](https://arxiv.org/abs/2409.03739v4). The ratio of the vector value to the classical bound is $`165/109`$, so the matrix certifies $`K_G(8)\ge165/109`$; this is not a record, since a larger lower bound due to Davie and Reeds (cited, not read) is printed in [Table I of Bene and Vértesi](https://arxiv.org/abs/2609.35399v1).

## Result

The $`120`$ unit vectors $`v_l`$ are $`(e_j\pm e_i)/\sqrt2`$ for $`i<j`$, and $`(\varepsilon_1,\dots,\varepsilon_7,1)/\sqrt8`$ with $`\varepsilon_i=\pm1`$ and an even number of minus signs; $`P_{lm}=\langle v_l,v_m\rangle`$. For a real square matrix $`M`$, $`L_1(M)`$ is the largest value of $`\sum_{l,m}M_{lm}a_lb_m`$ over signs $`a_l,b_m\in\{1,-1\}`$, and $`Q_d(M)`$ is the supremum of $`\sum_{l,m}M_{lm}\langle x_l,y_m\rangle`$ over unit vectors of $`\mathbb R^d`$.

**Theorem 1.**

```math
L_1\!\left(P-\tfrac{13}6I\right)=\frac{3052}3,\qquad Q_8\!\left(P-\tfrac{13}6I\right)=1540,
```

the latter attained by the vectors $`v_l`$, and unit vectors of $`\mathbb R^d`$ give no larger value for any $`d`$. The ratio is $`165/109`$.

Both values are exact: the classical bound is attained by two explicit sign vectors, which differ at $`22`$ lines, and the vector bound holds in every dimension. Multiplying by six gives $`L_1(U_{120})=6104`$ for the matrix with diagonal $`-7`$ and other entries $`0,\pm3`$.

## How the proof works

- **Roots and a potential.** With the roots $`r_l=\sqrt2\,v_l`$, positive in a fixed chamber with simple roots $`\alpha_1,\dots,\alpha_8`$, six times the value of signs $`a,b`$ is $`3\langle\tau(a),\tau(b)\rangle-13\sum_la_lb_l`$, where $`\tau(a)=\sum_la_lr_l`$ lies in twice the root lattice. With $`u=(a+b)/2`$ and $`w=(a-b)/2`$, both with values in $`\{-1,0,1\}`$, it equals $`g(u)-3|\tau(w)|^2-1560`$ for $`g(u)=3|\tau(u)|^2+26\cdot\#\{l:u_l=0\}`$.
- **The potential is bounded.** Every $`u`$ has $`g(u)\le7664`$, or is one of two special kinds with $`g=7676`$ or $`7670`$. The argument takes a counterexample with the largest $`g`$ and then the largest height of $`\tau`$: no single change of a value increases $`g`$, and simple reflections, which permute the lines with signs and keep $`g`$, make all $`\langle\alpha_i,\tau\rangle\ge0`$.
- **Labels on the Dynkin diagram.** Then each label $`\langle\alpha_i,\tau\rangle`$ is $`0`$, $`3`$ or at least $`6`$. A node with label $`3`$ has no neighbour with label $`0`$, so it has three neighbours with label $`3`$; only one node of the $`E_8`$ diagram has three neighbours, and the same argument applies to them, so no label is $`3`$.
- **The zero set.** So $`u`$ vanishes exactly on the positive roots spanned by the nodes $`J`$ of label $`0`$, and $`g(u)=7440+26s-6\sum\mathrm{ht}\,r`$ over these $`s`$ roots. If $`|J|\le6`$, a count of pairs of roots and a Cauchy–Schwarz inequality in the span of $`J`$ give $`g\le7656`$; $`|J|=8`$ gives $`3120`$; and the eight subsystems with one node removed give eight numbers, two of them special and the others at most $`7664`$.
- **Parity.** In the special cases $`|\tau(w)|^2`$ has the residue of $`|\tau(u)|^2`$ modulo four and is at least $`4`$, respectively $`2`$, because $`\tau(a)\in2Q`$ and the root lattice is even. In all cases six times the value is at most $`6104`$.
- **Vectors.** The lines form a tight frame, $`\sum_l\langle v_l,x\rangle^2=15|x|^2`$, which bounds the vector value by $`120\cdot15-\frac{13}6\cdot120=1540`$ in every dimension, attained by the lines.

For equal signs $`a=b=\mathbf 1`$ one has $`\tau=2\rho`$, the sum of the positive roots, with $`|2\rho|^2=2480`$, and six times the value is $`3\cdot2480-13\cdot120=5880<6104`$. The two special cases are zeros on the positive roots of a subsystem $`A_4+A_3`$ ($`16`$ roots, heights summing to $`30`$, so $`g=7440+26\cdot16-6\cdot30=7676`$) and of $`A_6+A_1`$ ($`22`$ roots, heights summing to $`57`$, so $`g=7440+26\cdot22-6\cdot57=7670`$). The two optimal sign vectors differ exactly at the $`22`$ positive roots of an $`A_6+A_1`$, so $`u=(a+b)/2`$ is of the second kind and $`7670-3|\tau(w)|^2-1560=6104`$ forces $`|\tau(w)|^2=2`$. The types are from a remark of the note, checked there by a computer program; the arithmetic is a substitution into the formulas above.

## Formal verification

Lean proves Theorem 1 with $`L_1`$ and $`Q_d`$ defined as suprema over signs and over unit vectors of every $`\mathbb R^d`$, together with all lemmas and propositions of the note. The kernel evaluates (`decide +kernel`) fixed tables: the coefficients of the $`120`$ roots, the Cartan matrix and the reflections, sums over the $`120`$ roots, a sum over the roots for each of the eight subsystems with one node removed, the two exceptional functions and the two sign vectors that attain the bound; no labellings, sets of nodes, sign vectors or functions $`u`$ are enumerated, and the labels are found by the argument above. Part of the vector bound and of the definitions is adapted from the package on the root lines of $`D_k`$ in this collection. Argued in the note, outside Lean: that the theorem shows that this matrix certifies $`K_G(8)\ge165/109`$, and the remark that the two special cases are the subsystems $`A_4+A_3`$ and $`A_6+A_1`$ and that the $`22`$ lines where the optimal signs differ are the positive roots of an $`A_6+A_1`$. Reading of the source: that the published file U120.txt agrees with $`6P-13I`$ up to the order and the signs of the lines, checked entry by entry with a computer program; and the dates set side by side, the first commit of J. Butler's repository with the claim below (26 November 2026) and the kernel check of this theorem (24 November 2026). Cited from the literature: the sentences of Marton, Diviánszky, Bene and Vértesi; Table I of Designolle, Vértesi and Pokutta with the heuristic ratio; Table I of Bene and Vértesi; and the public repository of J. Butler, which also claims $`L_1(U_{120})=6104`$ with a Lean 4 proof. Cited, not read: the lower bound of Davie and Reeds, as printed in Table I of Bene and Vértesi.

[The classical bound of the E8 matrix and the ratio 165/109](lean/EightBound/Main.lean#L96 "EightBound.main") · [Every sign vector gives at most 6104/6](lean/EightBound/Parity.lean#L46 "EightBound.signs_le") · [The potential g is bounded](lean/EightBound/Upper.lean#L674 "EightBound.good") · [No node carries the label three](lean/EightBound/Upper.lean#L494 "EightBound.no_three")

[Guide](GUIDE.pdf) · [Research note](e8-classical-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `EightBound`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
