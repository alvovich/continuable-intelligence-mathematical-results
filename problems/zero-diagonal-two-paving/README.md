# Two-paving of zero-diagonal Hermitian matrices: the attainment question of Weiss and Zarikian

Our theorem answers the attainment question of Weiss and Zarikian for Hermitian matrices with zero diagonal exactly as they posed it: there are no $`n`$ and no nonzero Hermitian matrix $`A`$ of order $`n`$ with zero diagonal and two-paving parameter $`\beta_2(A)=1`$, because for every such matrix the indices split into two sets on which both principal submatrices have smaller operator norm than $`A`$. Weiss and Zarikian call "the question of attainment in Theorem 1.3.1, i.e., whether or not there exists an $`A\in M^0_n(\mathbb C)_{sa}`$ with $`\beta_2(A)=1`$ … still open and of considerable interest" and list it again as item 2 of Remark 1.4.6, where their Table 1.4.3 suggested an affirmative answer with $`n\approx30`$ [Source paper, Remark 1.3.2 and Remark 1.4.6](https://doi.org/10.7153/oam-04-17). In addition, for every order the parameters are bounded by a constant below one. The note shows that the theorem also follows by a short argument from Theorem 11 of Casazza, Edidin, Kalra and Paulsen (2007) on pavings of projections, where the question is not mentioned; the question was not found answered in the sources read (search of 24 November 2026), and the sequel of Schmidt, Weiss and Zarikian (2011) was not read.

## Result

Matrices are complex and finite, with operator norms on Euclidean spaces. For a set $`S`$ of indices, $`A_S`$ is the principal submatrix with rows and columns in $`S`$, and $`S^c`$ is the complement. For $`A\ne0`$ of order $`n`$,

```math
\beta_2(A)=\min_S\frac{\max(\|A_S\|,\|A_{S^c}\|)}{\|A\|},
```

the minimum over all sets $`S`$ of indices; Weiss and Zarikian write $`M^0_n(\mathbb C)_{sa}`$ for the Hermitian $`n\times n`$ matrices with zero diagonal.

**Theorem.** (a) For every nonzero Hermitian matrix $`A`$ with zero diagonal there is a set $`S`$ of indices with $`\|A_S\|<\|A\|`$ and $`\|A_{S^c}\|<\|A\|`$. (b) There are no $`n`$ and nonzero Hermitian matrix $`A`$ of order $`n`$ with zero diagonal and $`\beta_2(A)=1`$. (c) For every $`n`$ there is $`c_n<1`$ with $`\beta_2(A)\le c_n`$ for all nonzero Hermitian matrices $`A`$ of order $`n`$ with zero diagonal.

The constant $`c_n`$ comes from compactness and is not explicit. Neither condition can be dropped: the identity matrix has $`\beta_2=1`$ in every order, and Weiss and Zarikian give $`\beta_2=1`$ for the non-Hermitian cyclic shift of order three. The partition comes from a paving theorem for positive contractions: if $`T\ge0`$, $`\|T\|\le1`$ and $`T_{ii}\le(r-1)/r`$ for all $`i`$, the indices can be coloured with $`r`$ colours so that $`\|T_S\|<1`$ for every colour class $`S`$. For two colours the diagonal bound $`\tfrac12`$ cannot be raised to $`\tfrac23`$: the projection $`1-\tfrac13J`$ of order three, with $`J`$ the matrix of ones, has a compression of norm one for every two-set partition.

## How the proof works

- **Rado's lemma and the Rado–Horn theorem.** If $`|F|\le r\dim\mathop{\mathrm{span}}\nolimits \{v_i:i\in F\}`$ for every set $`F`$ of indices, the indices can be coloured with $`r`$ colours so that the vectors of each colour are linearly independent. The proof deletes elements of the candidate sets one at a time; submodularity of dimension shows that some deletion always keeps the hypothesis.
- **Positive contractions.** For $`0\le Q\le1`$ with $`Q_{ii}\ge1/r`$, write $`Q=B^*B`$; since $`\mathop{\mathrm{tr}}\nolimits Q_F\le\mathop{\mathrm{rank}}\nolimits Q_F`$, the columns of $`B`$ satisfy the Rado–Horn condition, and each colour class $`S`$ has $`Q_S=B_S^*B_S`$ positive definite. With $`Q=1-T`$ and $`T_S\ge0`$ this gives $`\|T_S\|<1`$.
- **Reflections.** If $`R=R^*`$, $`R^2=1`$ and $`R`$ has zero diagonal, then $`Q=\tfrac12(1+R)`$ is a projection with diagonal $`\tfrac12`$. The two-colour partition makes $`Q_S`$ and $`Q_{S^c}`$ positive definite, the rank count forces $`|S|=|S^c|=\mathop{\mathrm{rank}}\nolimits Q`$, and a complement lemma makes $`(1-Q)_S`$ and $`(1-Q)_{S^c}`$ positive definite too. So $`1\pm R`$ is positive definite on both sets.
- **Dilation.** A Hermitian $`A`$ with $`\|A\|\le1`$ and zero diagonal is the corner of $`R=\begin{pmatrix}A&D\\D&-A\end{pmatrix}`$ with $`D=\sqrt{1-A^2}`$, which is a zero-diagonal reflection (Casazza, Edidin, Kalra and Paulsen). Restricting the partition of $`R`$ to the corner gives $`1\pm A_S`$ and $`1\pm A_{S^c}`$ positive definite, hence $`\|A_S\|,\|A_{S^c}\|<1=\|A\|`$.
- **The bound below one.** On the compact set of matrices of the class of norm one, $`\beta_2`$ is continuous and below one, so its maximum $`c_n`$ is below one; $`\beta_2`$ is unchanged by scaling.

For example (a matrix chosen here), the matrix $`A=\tfrac12(J-1)`$ of order three has zero diagonal, all other entries $`\tfrac12`$ and $`\|A\|=1`$. Any two of its three indices give the compression $`\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}`$ of norm $`\tfrac12`$, and a single index gives $`0`$, so $`\beta_2(A)=\tfrac12`$. The projection of the diagonal-bound example is $`1-\tfrac13J=\tfrac23(1-A)`$; its compressions to two indices have the eigenvalues $`\tfrac23(1\pm\tfrac12)`$, so norm one.

## Formal verification

Lean proves the theorem in all three parts, the paving theorem for positive contractions in every number of colours, the example of order three with diagonal $`\tfrac23`$, Rado's lemma and the direction of the Rado–Horn theorem used here, the trace and norm lemmas, the partition for positive contractions, the complement lemma, the partition of zero-diagonal reflections, the dilation, and the properties of $`\beta_2`$, including $`\beta_2=1`$ for the identity. The quotations of Weiss and Zarikian, Theorem 11 and Corollary 9 of Casazza, Edidin, Kalra and Paulsen, the results of Bodmann, Casazza, Paulsen and Speegle, Proposition 8.4 of Casazza, Fickus, Tremain and Weber, and the questions of Leake and Ravichandran, of Casazza and Tremain and of Popa and Vaes are quoted from these papers and are not formalized; the original papers of Rado, Horn and Edmonds are cited through Bodmann, Casazza, Paulsen and Speegle and were not read. That the theorem follows from Theorem 11 of Casazza, Edidin, Kalra and Paulsen by a short argument, and that the paving of positive contractions follows from the results of Bodmann, Casazza, Paulsen and Speegle by completing to a Parseval frame, is argued in the note.

[No nonzero zero-diagonal Hermitian matrix has parameter one](lean/TwoPaving/Main.lean#L170 "TwoPaving.main") · [A paving that lowers both norms](lean/TwoPaving/Main.lean#L55 "TwoPaving.exists_paving") · [Paving of positive contractions](lean/TwoPaving/Contraction.lean#L156 "TwoPaving.exists_paving_of_posSemidef") · [The Rado–Horn colouring](lean/TwoPaving/Rado.lean#L149 "TwoPaving.radoHorn")

[Guide](GUIDE.pdf) · [Research note](zero-diagonal-two-paving.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TwoPaving`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
