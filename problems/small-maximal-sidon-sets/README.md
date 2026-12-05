# Linear codes with distance five and covering radius three from three cubic curves

For every even $`m\ge4`$ we construct a binary linear code of length $`2^m+2^{m-1}-2`$, redundancy $`3m-2`$, minimum distance $`5`$ and covering radius $`3`$, which answers the question of Struik exactly as he posed it. In his 1994 thesis *Covering codes* (Construction 4.28, Remark 4.29) Struik built nonlinear codes with these parameters and wrote that it is not known in general whether linear codes with them exist. The same three curves give two further families of linear codes and maximal Sidon sets of size at most $`3\cdot2^{r/3}`$ in $`\mathbb F_2^r`$ for $`r\equiv3,4,5\pmod6`$, in the [related setting of small maximal Sidon sets, §3](https://arxiv.org/abs/2109.00292v3) of Redman, Rose and Walker; these concern the binary spaces $`\mathbb F_2^r`$, not Sidon sets of integers.

## Result

All codes are binary. A code has minimum distance $`d`$ if the least weight of a nonzero word is $`d`$, and covering radius $`R`$ if every vector is within distance $`R`$ of the code and some vector is at distance exactly $`R`$.

**Theorem 1.** For every even $`m\ge4`$ there is a linear code of length $`2^m+2^{m-1}-2`$, redundancy $`3m-2`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 2.** For every odd $`m\ge3`$ there is a linear code of length $`3\cdot2^m-3`$, redundancy $`3m`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 3.** For every odd $`m\ge5`$ there is a linear code of length $`3\cdot2^m-1`$, redundancy $`3m+2`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 4.** For $`r\equiv3,4,5\pmod6`$ there is a maximal Sidon set $`A`$ in $`\mathbb F_2^r`$ with $`|A|\le3\cdot2^{r/3}`$.

Theorem 2 has redundancy $`3`$ modulo $`6`$, one of the two classes ($`1`$ or $`3`$ modulo $`6`$) for which Etzion and Mounits asked for such codes with finite covering density; Theorem 3 answers no question found in the sources. The covering densities $`\beta(n)/2^r`$, with $`\beta(n)=\sum_{i\le3}\binom ni`$ the size of a ball of radius three, tend to $`9/4`$, $`9/2`$ and $`9/8`$. Every maximal Sidon set in a group of exponent two has $`|A|^3\ge|G|`$, so Theorem 4 has the right order $`2^{r/3}`$ in half of the residue classes; Redman, Rose and Walker proved an upper bound of order $`(r2^r)^{1/3}`$ for all $`r`$.

## The three curves

- **Construction.** Let $`F=\mathbb F_q`$, $`q=2^m`$, $`m`$ odd, so that cubing is a bijection of $`F`$ and $`s^2+s+1`$ has no root. In $`L\times F^3`$, with $`L`$ a group of exponent two and labels $`l_1,l_2,l_3\in L`$, take $`C_1=\{(l_1;x,0,x^3)\}`$, $`C_2=\{(l_2;0,y,y^3)\}`$, $`C_3=\{(l_3;z,z,z^3)\}`$ and $`A=C_1\cup C_2\cup C_3`$.
- **Sidon property.** Four points of $`A`$ with sum zero have the same parameter sum on each curve, and the cubic coordinate forces the relation to be trivial; for four points on one curve this is $`(x+y)(x+z)(y+z)=0`$.
- **Every vector is a sum of three points.** A point with label $`l_1+l_2+l_3`$ is a sum of one point from each curve, because cubing is a bijection. For the labels $`l_i`$ the index-two image of $`s\mapsto s^2+s`$ shows that one of two quadratic equations is solvable. So $`A`$ is a maximal Sidon set with $`3q-2`$, $`3q-1`$ or $`3q`$ elements for $`L=0`$, $`\mathbb F_2`$ or $`\mathbb F_2^2`$.
- **From Sidon sets to codes.** The nonzero points of $`A`$ as columns of a parity check matrix give distance at least $`5`$ (Sidon) and covering radius at most $`3`$ (sums of three); five points with sum zero give distance exactly $`5`$, and $`(n+1)^2<2^r`$ gives radius exactly $`3`$. For $`m=4`$ of Theorem 1, the $`23`$ nonzero points for $`q=8`$, $`L=\mathbb F_2^2`$ cover $`\mathbb F_2^{11}`$ exactly by sums of at most three ($`1+23+253+1771=2^{11}`$), and a quotient by one difference gives the code of length $`22`$ and redundancy $`10`$.

## Formal verification

Lean proves the four theorems with codes as subspaces of $`(\mathbb Z/2)^n`$, mathlib's Hamming norm and distance, minimum distance and covering radius in their exact form (both bounds), and redundancy as $`n`$ minus the dimension. It also proves the lower bound $`|A|^3\ge|G|`$ for maximal Sidon sets, every lemma of the construction, the dictionary between Sidon sets and codes, the case of $`23`$ vectors in $`\mathbb F_2^{11}`$, the ball size and the limits of the covering densities. Struik's sentence and his note on the punctured Golay code, the question of Etzion and Mounits, the results of Redman, Rose and Walker, of Czerwinski and Pott on the dictionary, and of Davydov, Marcugini, Pambianco and Wu are cited and lie outside Lean; the codes of Etzion and Greenberg are cited, not read, through Etzion and Mounits.

[Struik's parameters, linear](lean/SmallMaximalSidon/Families.lean#L247 "SmallMaximalSidon.main_struik") · [Redundancy 3m](lean/SmallMaximalSidon/Families.lean#L174 "SmallMaximalSidon.main_three") · [Redundancy 3m + 2](lean/SmallMaximalSidon/Families.lean#L221 "SmallMaximalSidon.main_five") · [Small maximal Sidon sets](lean/SmallMaximalSidon/Main.lean#L161 "SmallMaximalSidon.main_sidon")

[Guide](GUIDE.pdf) · [Research note](small-maximal-sidon-sets.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SmallMaximalSidon`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
