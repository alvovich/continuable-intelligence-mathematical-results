# Two conjectures on two-colour Rado numbers of three-term equations

We prove Conjecture 6.1 of Gasarch, Moriarty and Tumma and refute their Conjecture 3.7, each exactly as they posed it: the two-colour Rado number of $`x+qy=q^2z`$ is $`q\lceil q^2/2\rceil`$ for every $`q\ge2`$, and the value $`a^2`$ conjectured for $`x+ay=abz`$ with $`a\ge2b-1`$ fails for every pair $`a=mb`$ with $`m\ge2`$ and $`b\ge m^2+m+1`$. The smallest pair of this family is $`a=14`$, $`b=7`$: the interval $`\{1,\dots,196\}`$ has a two-colouring without a solution of $`x+14y=98z`$ in one colour. [Source paper, Conjectures 3.7 and 6.1](https://arxiv.org/abs/1206.4885v1)

## Result

For positive integers $`a,c`$ let $`R(x+ay=cz)`$ be the least $`N`$, if it exists, such that every colouring of $`\{1,\dots,N\}`$ with two colours has a solution $`(x,y,z)`$ in one colour; $`x,y,z`$ need not be distinct.

**Theorem 1.** For every $`q\ge2`$,

```math
R(x+qy=q^2z)=\begin{cases}q^3/2, & q \text{ even},\\ (q^3+q)/2, & q \text{ odd},\end{cases}
\qquad\text{that is}\qquad R(x+qy=q^2z)=q\left\lceil q^2/2\right\rceil .
```

The value is exact in both directions: every two-colouring of $`\{1,\dots,q\lceil q^2/2\rceil\}`$ has a solution in one colour, and every shorter interval has a colouring without one. For $`q=2,3,4,5`$ the values are $`4, 15, 32, 65`$.

**Theorem 2.** Let $`m\ge2`$, $`b\ge m^2+m+1`$ and $`a=mb`$. Then $`a\ge2b-1`$, and $`\{1,\dots,a^2\}`$ has a colouring with two colours and no solution of $`x+ay=abz`$ in one colour. In particular $`R(x+ay=abz)\ne a^2`$.

The same paper proves $`R(x+ay=abz)\ge a^2`$ (its Theorem 3.5) and equality for $`b=2`$ (its Theorem 3.6); Theorem 2 shows that the upper half of Conjecture 3.7 fails. At $`q=1`$ the formula of Conjecture 6.1 gives $`1`$, which is not the Rado number of $`x+y=z`$, because $`x=y=z=1`$ is not a solution; this is why $`q\ge2`$. Pairs $`a\ge2b-1`$ outside the family of Theorem 2 are not treated.

## How the proof works

- **Solutions have a fixed shape.** Every solution of $`x+ay=abz`$ has $`x=at`$ with $`t+y=bz`$. So a solution is a triple $`(t,y,z)`$ on the line $`t+y=bz`$, coloured by the colours of $`at`$, $`y`$ and $`z`$, with $`t\le\lfloor N/a\rfloor`$.
- **A colouring for the family of Theorem 2.** Put $`T=\lfloor N/a\rfloor`$ and $`v=\lfloor(N+T)/b\rfloor`$. Colour $`n`$ red if $`n<b`$, or $`n>v`$ and $`b\nmid n`$, or $`ab\mid n`$; otherwise blue. Then $`at`$ is red exactly when $`b\mid t`$. If $`b\mid t`$, a red $`y`$ must be a multiple of $`ab`$, which pushes $`z`$ into the blue range $`b<z\le v`$. If $`b\nmid t`$, a blue $`y`$ is at most $`v`$, so $`bz\le v+T`$, and $`v+T<b^2`$ forces the red value $`z<b`$. At $`N=a^2`$ one has $`T=a`$, $`v=ma+m`$ and $`v+T=m^2b+mb+m`$, which is below $`b^2`$ once $`b\ge m^2+m+1`$.
- **A colouring below the value of Theorem 1.** When $`2\lfloor N/q\rfloor<q^2`$, put $`T=\lfloor N/q\rfloor`$, $`J=\lfloor T/q\rfloor`$ and colour $`n`$ blue if $`q\mid n`$ and $`q^2\nmid n`$, or if $`n=qj+s`$ with $`1\le j,s\le J`$; otherwise red. The inequality $`J+\lfloor(T+J)/q\rfloor<q`$ makes the two cases $`q\mid t`$ and $`q\nmid t`$ end in a contradiction, by the same two-case argument as for the previous colouring.
- **Every colouring of $`\{1,\dots,qT\}`$ with $`T=\lceil q^2/2\rceil`$ has a monochromatic solution.** Suppose not. Then in every triple $`(t,y,z)`$ with $`t\le T`$, two equal colours force the third to differ. Call $`t`$ a change from colour $`c`$ if $`qt`$ has colour $`c`$, $`t+q\le T`$ and $`q(t+q)`$ has the other colour. The triples $`(t,qz-t,z)`$ and $`(t+q,qz-t,z+1)`$ show that a change from $`c`$ carries colour $`c`$ from $`z`$ to $`z+1`$, so one change paints a whole run of numbers. Following these runs, the note excludes changes from both colours together, then changes from red, then changes from blue. Hence the colour of $`qt`$ depends only on $`t`$ modulo $`q`$, and in each of the two cases for the colour of $`q^2`$ a short chain of triples gives some number both colours. The small cases $`q=2,3`$, where $`\lfloor q/2\rfloor=1`$, are treated separately.

For $`a=14`$, $`b=7`$ the colouring of Theorem 2 has $`T=14`$, $`v=30`$ and $`v+T=44<49`$: the numbers $`7,\dots,30`$ and the multiples of $`7`$ above $`30`$ other than $`98`$ and $`196`$ are blue, and all other numbers in $`\{1,\dots,196\}`$ are red. For instance $`98+14\cdot98=98\cdot15`$ has $`98`$ red and $`15`$ blue, and $`14+14\cdot13=98\cdot2`$ has $`14`$, $`13`$ blue and $`2`$ red.

## Formal verification

Lean defines the Rado number literally, as the least $`N`$ such that every two-colouring of the natural numbers has a solution with $`1\le x,y,z\le N`$ in one colour, and proves both theorems in that form: the value of Theorem 1 for every $`q\ge2`$, with existence and minimality, and for every pair of Theorem 2 the inequality $`a\ge2b-1`$, the colouring of $`\{1,\dots,a^2\}`$ and $`R\ne a^2`$. It also proves the three lemmas behind them, the arithmetic inequality of the lower bound, the parameter identities and each paragraph of the upper-bound argument, the shape of the solutions, the pair $`(14,7)`$, the values $`4`$ and $`15`$ for $`q=2,3`$, and that $`1`$ is not the Rado number of $`x+y=z`$. The statements about the literature, namely the wording of the two conjectures, Theorems 3.5 and 3.6 of the source and the upper bound $`a^3-a^2`$ of Banerjee for $`x+ay=a^2z`$, are cited and lie outside Lean.

[Rado number of x + qy = q²z for every q ≥ 2](lean/TwoColourRado/Main.lean#L70 "TwoColourRado.main_square") · [The family against the value a²](lean/TwoColourRado/Product.lean#L88 "TwoColourRado.main_product") · [Every colouring of 1, …, qT has a solution in one colour](lean/TwoColourRado/Main.lean#L48 "TwoColourRado.forces_square") · [A colouring without solutions for a = mb](lean/TwoColourRado/Product.lean#L8 "TwoColourRado.not_forces_product")

[Guide](GUIDE.pdf) · [Research note](two-colour-rado-numbers.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TwoColourRado`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
