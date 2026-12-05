# T-count and T-depth of products of linked layers of Pauli rotations

We prove, in a precise form that we state, that the ancilla-free T-count of a product of Pauli rotations $`\exp(-i\pi P/8)`$ on $`n`$ qubits, written in layers of commuting independent Pauli operators such that every nontrivial product of operators of a layer anticommutes with some operator of the preceding layer, is the number $`N`$ of rotations, and that for $`r\ge1`$ layers with $`N>n(r-1)`$ the T-depth is $`r`$. The problem comes from a list of open problems drawn from the research literature. For one qubit the T-count equals the denominator exponent of the channel representation, and Gosset, Kliuchnikov, Mosca and Russo note that this characterization "does not appear to generalize to $`n>1`$ qubits" [Related setting, Section 6](https://arxiv.org/abs/1308.4134v1); whether a closed characterization exists for $`n\ge2`$ is asked in [a related question, Section IX](https://arxiv.org/abs/2608.22801v1), and is the next question beyond the class treated here. For one layer the T-count is Lemma 2.4 of [Kliuchnikov](https://arxiv.org/abs/2202.04163v1); for $`n\ge2`$ and at least two nonempty layers the statement was not found in the sources read in a search of 24 November 2026.

## Result

The $`n`$-qubit Pauli operators $`P_p`$ carry labels $`p\in(\mathbb F_2^2)^n`$ (at each qubit $`1,X,Z,Y`$ have labels $`(0,0),(1,0),(0,1),(1,1)`$), and $`P_p`$, $`P_q`$ anticommute exactly when $`\omega(p,q)=\sum_j(p_{j,1}q_{j,2}+p_{j,2}q_{j,1})=1`$. For a sign $`s`$ put $`R(sP_p)=\cos\frac\pi8-i\,s\sin\frac\pi8\,P_p`$. A Clifford unitary maps every Pauli operator by conjugation to a Pauli operator up to sign; phases are Clifford. The T-count of a unitary $`U`$ is the least $`m`$ with $`U=C_0T_{j_1}C_1\cdots T_{j_m}C_m`$, $`C_i`$ Clifford and $`T=\mathrm{diag}(1,e^{i\pi/4})`$ on single qubits, without ancillas; the T-depth is the least $`d`$ with $`U=C_0L_1C_1\cdots L_dC_d`$, each $`L_i`$ a product of gates $`T`$ on a set of qubits.

A layer is a list of signed Pauli operators that commute pairwise and whose labels are linearly independent over $`\mathbb F_2`$; $`\langle L\rangle`$ is the span of its labels. A layer $`L'`$ is linked to $`L`$ if every $`q\in\langle L'\rangle`$, $`q\ne0`$, has $`\omega(p,q)=1`$ for some label $`p`$ of $`L`$. A word $`L_1,\dots,L_r`$ is layered if every $`L_{i+1}`$ is linked to $`L_i`$; its product is the product of its rotations in the order of writing.

**Theorem 1.** Let $`L_1,\dots,L_r`$ be a word of layers on $`n`$ qubits that is layered, or becomes layered when read in the reversed order, with $`N`$ rotations and product $`U`$. (a) The T-count of $`U`$ is $`N`$. (b) If $`r\ge1`$ and $`N>n(r-1)`$, the T-depth of $`U`$ is $`r`$; this holds whenever $`r,n\ge1`$ and every layer has $`n`$ operators.

**Corollary 2.** If $`P_1,\dots,P_N`$ are nonidentity Pauli operators and $`P_i`$, $`P_{i+1}`$ anticommute for all $`i<N`$, then for all signs $`R(\pm P_1)\cdots R(\pm P_N)`$ has T-count $`N`$; if also $`P_N`$, $`P_1`$ anticommute, or $`N=0`$, its $`m`$-th power has T-count $`mN`$.

**Proposition 3.** For $`n\ge1`$ the product of $`R(X_1),\dots,R(X_n),R(Z_1),\dots,R(Z_n)`$ has T-count $`2n`$ and T-depth $`2`$.

For an arbitrary word there is an exact criterion for the exponent. Let $`\sigma_p`$ act on functions $`v:(\mathbb F_2^2)^n\to\mathbb F_2`$ by $`(\sigma_pv)(q)=v(q)+v(q+p)`$ if $`\omega(p,q)=1`$ and $`0`$ otherwise, and say that $`X`$ has exponent at most $`k`$ if $`\sqrt2^{\,k}X=\sum_q(a_q+b_q\sqrt2)P_q`$ with integers $`a_q,b_q`$.

**Theorem 4.** Let $`U=R(s_1P_{p_1})\cdots R(s_NP_{p_N})`$, $`N\ge1`$. All $`U^*P_qU`$ have exponent at most $`N`$; they all have exponent at most $`N-1`$ if and only if $`\sigma_{p_N}\cdots\sigma_{p_1}=0`$. If this product is not zero, the T-count of $`U`$ is $`N`$.

The linking condition cannot be dropped: $`R(P)R(-P)=1`$. Theorem 4 is exact for the exponent and only sufficient for the T-count; the note does not claim it as a new criterion (see below).

## How the proof works

- **One rotation on Pauli operators.** Conjugation by $`R(sP_p)`$ fixes $`P_q`$ if $`\omega(p,q)=0`$, and maps it to $`(P_q\pm P_{q+p})/\sqrt2`$ if $`\omega(p,q)=1`$.
- **Residues modulo $`\sqrt2`$.** Write an operator as $`\sqrt2^{-k}\sum_qc_qP_q`$ with $`c_q\in\mathbb Z[\sqrt2]`$ and reduce the coefficients modulo $`\sqrt2`$ to a function $`\rho:(\mathbb F_2^2)^n\to\mathbb F_2`$. One rotation raises $`k`$ by one and maps $`\rho`$ to $`\sigma_p\rho`$; a nonzero residue means that the exponent is exactly $`k`$. Clifford unitaries keep the exponent and a gate $`T`$ is $`R(Z)`$ up to a phase, so a circuit with $`m`$ gates $`T`$ raises it by at most $`m`$. Starting from one $`P_q`$ this proves Theorem 4 and the lower bound T-count $`\ge N`$ whenever $`\sigma_{p_N}\cdots\sigma_{p_1}\ne0`$.
- **The residue survives a layer.** If $`v(q)=1`$, $`v`$ vanishes on $`q+g`$ for $`0\ne g\in\langle L\rangle`$, and $`\omega(p,q)=1`$ for all labels $`p`$ of $`L`$, then after the maps $`\sigma_p`$ of $`L`$ the value at $`q`$ is still $`1`$, and the image is invariant under the shifts by labels of $`L`$.
- **The residue passes to the next layer.** By linear algebra over $`\mathbb F_2`$, linking of $`L'`$ to $`L`$ lets one move from a point $`q_0`$ with value $`1`$ to a point $`q_0+g`$, $`g\in\langle L\rangle`$, that anticommutes with every operator of $`L'`$ and still has value $`1`$, while linking makes the residue vanish at $`q_0+g+h`$, $`0\ne h\in\langle L'\rangle`$. So for a layered word the product of the maps $`\sigma_p`$ is not zero. For a word layered in reverse one applies this to $`U^*`$.
- **Upper bounds.** A Clifford unitary maps the operators of one layer to $`\pm Z_{j}`$ on distinct qubits, so the product of a layer is a product of $`|L|`$ gates $`T`$ between Clifford unitaries. A word of $`r`$ layers thus has a circuit with $`N`$ gates $`T`$ in $`r`$ layers.
- **T-depth.** A circuit of T-depth $`d`$ has at most $`nd`$ gates $`T`$, so $`d\le r-1`$ would give $`N\le n(r-1)`$.

For $`n=2`$ and the word $`\{X_1,X_2\},\{Z_1,Z_2\}`$ of Proposition 3 (a substitution into the definition of $`\sigma_p`$, not printed in the note), start from the residue of $`P_{Z_1Z_2}`$. The maps of $`X_1`$, $`X_2`$, $`Z_1`$, $`Z_2`$ give the supports $`\{Z_1Z_2,Y_1Z_2\}`$, then $`\{Z_1Z_2,Z_1Y_2,Y_1Z_2,Y_1Y_2\}`$, then $`\{X_1Z_2,X_1Y_2,Y_1Z_2,Y_1Y_2\}`$, then $`\{X_1X_2,X_1Y_2,Y_1X_2,Y_1Y_2\}`$, never empty, so $`U^*P_{Z_1Z_2}U`$ has exponent $`4`$ and the T-count is $`4`$. Two layers of two gates $`T`$ between Hadamard gates realize the product, and a circuit of T-depth one has at most two gates $`T`$, so the T-depth is $`2`$.

## Formal verification

Lean proves Theorems 1 and 4, Corollary 2, Proposition 3, all lemmas and propositions behind them, and $`R(P)R(-P)=1`$, for Clifford unitaries defined by their action on Pauli operators and for ancilla-free circuits in which Clifford unitaries and global phases are free. Argued in the note, outside Lean: that a gate $`T^*`$ is $`T`$ times a Clifford unitary and counts as one gate $`T`$, and that the T-count $`2n`$ of Proposition 3 also follows from the stabilizer-nullity bound of Jiang and Wang, whose value is two per qubit here. Reading of the source: that Corollary 2 for $`n=1`$ is the induction in the proof of Theorem 1 of Gosset, Kliuchnikov, Mosca and Russo, that Theorem 4 is the iteration of the proved half of Lemma 8 of Kam, Mahasinghe, De Silva, Cadet and Wang together with the bound T-count $`\ge`$ exponent, and that Theorem 1(a) for one layer and the second part of the diagonalization are Lemma 2.4 and Proposition 2.2 of Kliuchnikov. Cited from the literature: the channel representation, exponent and Theorem 1 of Gosset, Kliuchnikov, Mosca and Russo; the bounds T-count $`\ge`$ exponent and T-depth $`\ge`$ T-count$`/n`$ of Gheorghiu, Mosca and Mukhopadhyay and Corollary 2 of Kam et al., with their Lemmas 7 and 8 and Sections VII and IX; Lemma 2.4, Proposition 2.2 and Theorem 4.2 of Kliuchnikov; Theorems 7 and 11 of Jiang and Wang; the exact T-counts of layers of CCZ gates, by a different bound and for circuits without Hadamard gates, of [Mazumder, Sections 3 and 4](https://arxiv.org/abs/2610.01024v3); and [Gottesman, Section 3](https://arxiv.org/abs/quant-ph/9807006v1): "R, P, and CNOT, applied to arbitrary qubits or pairs of qubits, generate the full Clifford group C", where $`R`$ is the Hadamard matrix, $`P=\mathrm{diag}(1,i)`$ and $`C`$ is the normalizer of the Pauli group. Gottesman leaves global phases implicit there (reading of the source); with the phases this is the group of Clifford unitaries defined above (argued in the note). The proofs do not use this fact: the lower bounds hold for the group defined above, and the upper bounds use explicit Clifford matrices and phases.

[Exact T-count and T-depth of layered words](lean/PauliLayers/Main.lean#L192 "PauliLayers.main") · [Exponent criterion for arbitrary words](lean/PauliLayers/Main.lean#L301 "PauliLayers.main_criterion") · [Residues of a layered word never vanish](lean/PauliLayers/Growth.lean#L242 "PauliLayers.run_layered_ne_zero") · [Anticommuting chains of rotations](lean/PauliLayers/Sanity.lean#L54 "PauliLayers.tCount_chain")

[Guide](GUIDE.pdf) · [Research note](pauli-layer-t-count.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PauliLayers`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
