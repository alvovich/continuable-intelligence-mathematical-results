# Stabilizer rank of two, three and four copies of the T state

We prove, in a precise form that we state, that the stabilizer rank of two, three and four copies of the qubit T state is two, three and four, with a proof of the lower bounds that uses a stabilizer state only through its support and the action of translations on its amplitudes. Bravyi, Smith and Smolin define the stabilizer rank, give the upper bounds $`2,3,4,6,7`$ for two to six copies of the state $`|H\rangle`$, which is the T state up to a Clifford operation and a phase, and write: "We believe that these upper bounds are tight" [Source paper, Section I and Appendix B](https://arxiv.org/abs/1506.01396v1). The theorem consists of the rows of two, three and four copies of this conjecture, and these three values were known before: two copies are elementary, and the lower bounds for three and four copies had been certified by running through all $`1{,}080`$ and $`36{,}720`$ stabilizer states. What is ours is the proof; in the sources read by 24 November 2026 we found no proof of the lower bounds for three or four copies without such a run.

## Result

Let $`V=\mathbb F_2^m`$, write $`v\cdot x=\sum_jv_jx_j\in\mathbb F_2`$ and $`|x|`$ for the number of ones of $`x\in V`$. A vector of $`m`$ qubits is a function $`f:V\to\mathbb C`$, its amplitudes in the computational basis, and the Pauli operators act by $`(Z^vX^uf)(x)=(-1)^{v\cdot x}f(x+u)`$. A stabilizer state is a vector $`f\ne0`$ that is an eigenvector of every $`Z^vX^u`$ with $`(u,v)`$ in some subspace $`L\subseteq V\times V`$ of dimension $`m`$; nothing is normalized. The stabilizer rank $`\chi(f)`$ is the least $`r`$ with $`f=\sum_{j=1}^rc_jf_j`$, $`c_j\in\mathbb C`$, $`f_j`$ stabilizer states. With $`\zeta=e^{i\pi/4}`$ let $`T_m(x)=\zeta^{|x|}`$, the amplitudes of $`(|0\rangle+\zeta|1\rangle)^{\otimes m}`$.

**Theorem 1.**

```math
\chi(T_2)=2,\qquad \chi(T_3)=3,\qquad \chi(T_4)=4 .
```

Each value holds in both directions: $`T_m`$ is a combination of $`m`$ stabilizer states, and of no fewer. Every vector obtained from a basis vector by Hadamard, phase and CNOT gates and nonzero factors is a stabilizer state in this sense, so the lower bounds hold for the stabilizer states of the source; the vectors of the decompositions have the explicit form $`c\,\prod_ji^{l_jx_j}(-1)^{x\cdot Bx}`$ on a coset $`x_0+U`$ and zero elsewhere, the form used for stabilizer states by Qassim, Pashayan and Gosset and by Peleg, Shpilka and Volk. The state is the edge orbit of the stabilizer octahedron; the face orbit, five or more copies and approximate rank are not treated. That the proof does not list stabilizer states is a property of the proof, not a part of the formula proved.

## How the proof works

- **Good vectors.** A stabilizer state $`f`$ is supported on a coset of a subspace $`U`$ (if $`f(x)f(y)\ne0`$ then $`x+y\in U`$), and for $`u\in U`$ there are $`\mu`$ with $`\mu^4=1`$ and $`v`$ with $`f(x+u)=\mu(-1)^{v\cdot x}f(x)`$ for all $`x`$. The proof is a dimension count: the $`u`$-parts of $`L`$ and the annihilator of its pure $`Z`$-part are the same subspace. Call such vectors good. Two consequences: $`f(y+u)f(x)=\pm f(x+u)f(y)`$ whenever $`f(x)`$ and $`f(x+u)`$ are nonzero, and up to a factor $`f`$ takes values in $`\{0,\pm1,\pm i\}\subset K=\mathbb Q(i)`$.
- **Descent over $`\mathbb Q(i)`$.** Write $`T_m=E_m+\zeta O_m`$, where $`E_m(x)=i^{|x|/2}`$ on even weights and $`O_m(x)=i^{(|x|-1)/2}`$ on odd weights, both with values in $`K`$. Since $`\zeta\notin K`$, the numbers $`1,\zeta`$ are independent over $`K`$, and a decomposition of $`T_m`$ into $`r`$ stabilizer states makes $`E_m`$ and $`O_m`$ combinations, with coefficients in $`K`$, of the same $`r`$ good vectors. This step, and the reductions to two and three vectors drawn from it, are stated in the description of a certificate script of the stabrank repository, which then runs through all stabilizer states; the next three steps replace that run.
- **Two copies.** If $`T_2`$ were good, then $`10\in U`$ and $`\zeta=T_2(10)/T_2(00)=\mu`$ with $`\mu^4=1`$; but $`\zeta^4=-1`$.
- **Three copies.** No nonzero $`aE_3+bO_3`$ with $`a,b\in K`$ is good. For $`a,b\ne0`$ the strings $`x=000`$, $`x+u=100`$, $`y=010`$, $`y+u=110`$ give $`ai\cdot a=\pm b\cdot b`$, so $`(b/a)^2=\pm i`$, which no element of $`K`$ satisfies; the cases $`a=0`$ or $`b=0`$ are similar. If two stabilizer states sufficed, eliminating one good vector from $`E_3=\alpha_1g_1+\alpha_2g_2`$, $`O_3=\beta_1g_1+\beta_2g_2`$ would leave a good vector of this form.
- **Four copies.** Translation by $`1111`$ multiplies $`E_4`$ by $`\varepsilon`$ ($`1`$ at weight two, $`-1`$ otherwise) and $`O_4`$ by $`\delta`$ ($`i`$ at weight one, $`-i`$ otherwise). In a sum $`f+g=aE_4+bO_4`$ of two good vectors with $`a,b\ne0`$, each summand contains $`1111`$ in its subspace, so translation by $`1111`$ multiplies it by a function $`\mu(-1)^{v\cdot x}`$. Neither $`\varepsilon`$ on the even strings nor $`\delta`$ on the odd strings agrees with such a function up to sign: on four strings with sum zero the product of $`\mu(-1)^{v\cdot x}`$ is $`\mu^4=1`$, while the product of $`\varepsilon`$, respectively $`\delta`$, is $`-1`$. A case split on the signs of $`\mu^2`$ and $`\nu^2`$ turns this into a contradiction. With three stabilizer states, eliminating each good vector in turn leaves a sum of two, so one of $`E_4`$, $`O_4`$ would be a single good vector, which a fixed set of four strings excludes.
- **Upper bounds.** $`T_2=(|00\rangle+i|11\rangle)+\zeta(|01\rangle+|10\rangle)`$; $`T_4`$ is the product of this decomposition with itself; for three copies see below.

For three copies let $`s(x)=i^{|x|}`$, $`t(x)=i^{|x|}(-1)^{x_1x_2+x_1x_3+x_2x_3}`$ and $`h=|000\rangle+|111\rangle`$. On the weights $`0,1,2,3`$ the vector $`s`$ is $`1,i,-1,-i`$, $`t`$ is $`1,i,1,i`$ and $`h`$ is $`1,0,0,1`$, and

```math
T_3=-\tfrac i2(1+\zeta)\,s+\tfrac i2(1-\zeta)\,t+(1+i\zeta)\,h
```

takes the values $`1,\zeta,i,i\zeta`$ there.

## Formal verification

Lean proves Theorem 1 for the stabilizer states defined above, with the stabilizer rank as the infimum of the lengths of decompositions, together with all propositions and lemmas of the note: the descent over $`\mathbb Q(i)`$, the good-vector properties of stabilizer states, the three lower bounds, the three decompositions, and the checks of the definition (the explicit form and the Hadamard, phase and CNOT orbit of a basis vector are stabilizer states, and $`T_1`$ is not one). The finite case distinctions of the proof are the coordinate and bit in the lemma on four strings, the sixteen functionals on $`\mathbb F_2^4`$, weights of given strings, the four values of $`\mu`$, the signs of $`\mu^2`$ and $`\nu^2`$, which coefficients vanish, and the $`4`$, $`8`$ and $`16`$ values of the three decomposition identities; stabilizer states, their supports and their phase functions are not listed. Argued in the note, outside Lean: that the rank of copies of $`|H\rangle`$ equals the rank of copies of the T state, because the two states are Clifford-equivalent up to a phase and Clifford operators permute stabilizer states. The note also mentions, without proof and without using it, the standard fact that every stabilizer state in the sense above spans the ray of a stabilizer state of the source. Cited from the literature: the definition, the upper bounds and the conjecture of Bravyi, Smith and Smolin; the values stated by Bravyi, Browne, Calpin, Campbell, Gosset and Howard and by Qassim, Pashayan and Gosset, and the latter's refutation of the row of six copies; the Clifford equivalence of $`|H\rangle`$ and the T state from Peleg, Shpilka and Volk; Proposition 1 of Labib and Russo, a floating-point exhaustive search for four copies; the exact certificates of the stabrank repository and the description of its descent step; the request of the QIQC Open Problem Zoo for five, six and seven copies. Cited, not read: a further exhaustive search for four copies by Jardine (only the description of the record was read).

[Stabilizer rank of two, three and four copies of the T state](lean/StabRankGalois/Main.lean#L17 "StabRankGalois.main") · [Descent over Q(i)](lean/StabRankGalois/Galois.lean#L121 "StabRankGalois.descent") · [Three copies need three stabilizer states](lean/StabRankGalois/Parts.lean#L170 "StabRankGalois.three_le") · [No sum of two good vectors on four qubits](lean/StabRankGalois/Four.lean#L297 "StabRankGalois.not_two") · [Four copies need four stabilizer states](lean/StabRankGalois/Four.lean#L426 "StabRankGalois.four_le")

[Guide](GUIDE.pdf) · [Research note](stabilizer-rank-galois.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `StabRankGalois`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
