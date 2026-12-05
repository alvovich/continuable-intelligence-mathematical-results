# Zaremba's conjecture for the powers of ten

We settle the case of the denominators $`q=10^n`$, $`n\ge1`$, and $`q=2\cdot10^n`$, $`n\ge0`$, of Zaremba's conjecture in its strong form: for each such $`q`$ there is an integer $`a`$ coprime to $`q`$ such that every partial quotient of $`a/q`$ is at most $`5`$. The strong form asks this for every $`q\ge2`$; our theorem concerns only these two families of denominators and does not decide the conjecture for other $`q`$. [Strong form as stated by Dubno](https://arxiv.org/abs/2310.11279v1)

## Result

For $`0<a<q`$ write $`a/q=[0;a_1,\dots,a_r]`$ with $`a_r\ge2`$; the $`a_i`$ are the quotients of the Euclidean algorithm for $`q`$ and $`a`$. The strong form of Zaremba's conjecture says that every $`q\ge2`$ has some $`a`$, coprime to $`q`$, with all $`a_i\le5`$.

**Theorem 1.** The strong form holds for $`q=10^n`$, $`n\ge1`$.

**Theorem 2.** The strong form holds for $`q=2\cdot10^n`$, $`n\ge0`$.

For the small exponents the fractions $`\frac3{10}`$, $`\frac{19}{100}`$, $`\frac{171}{1000}`$ and $`\frac12`$, $`\frac9{20}`$, $`\frac{59}{200}`$, $`\frac{413}{2000}`$ serve. The strong form is known for the powers of $`2`$, $`3`$, $`5`$ (Niederreiter; cited, not read, as named by Dubno and by Shulga), of $`6`$ (Yodphotong and Laohakosol; cited, not read, as named by Dubno), and of $`12`$ and $`18`$, as surveyed by Dubno; for $`10^n`$ the bound $`9`$ in place of $`5`$ follows from a theorem of Shulga.

## How the proof works

- **Words and matrices.** For a word $`w=(a_1,\dots,a_r)`$ the product $`M(w)=\prod\begin{pmatrix}a_i&1\\1&0\end{pmatrix}=\begin{pmatrix}q&b\\a&s\end{pmatrix}`$ encodes $`[0;a_1,\dots,a_r]=a/q`$ and $`[0;a_r,\dots,a_1]=b/q`$; it is multiplicative, reversing the word transposes it, and $`\det M(w)=\pm1`$ gives $`\gcd(a,q)=1`$.
- **Folding.** For words $`u,v`$ with letters at most $`5`$ and an integer $`x`$, the matrix $`F(u,x,v)=M(u)\begin{pmatrix}x&-1\\1&0\end{pmatrix}M(v)^{\mathsf T}`$ has the denominator $`xq_uq_v+b_uq_v-q_ub_v`$. When $`v`$ ends with one of two prescribed shapes, an identity such as $`\begin{pmatrix}x&-1\\1&0\end{pmatrix}\begin{pmatrix}k&1\\1&0\end{pmatrix}=\begin{pmatrix}x-1&1\\1&0\end{pmatrix}\begin{pmatrix}1&1\\1&0\end{pmatrix}\begin{pmatrix}k-1&1\\1&0\end{pmatrix}`$ shows that $`F`$ is again the matrix of a word with letters at most $`5`$, for $`2\le x\le5`$, and for $`x=1`$ when $`u=v`$.
- **Pairs fold at the factor 5/2.** A pair for $`q`$ is two such words with the same denominator $`q`$ whose numerators differ by $`\frac q2`$ and whose reversed numerators differ by $`\pm\frac q2`$, with prescribed first and last letters. Folding each word with itself gives pairs for $`xq^2`$, $`1\le x\le5`$; folding the two words with each other, with $`x=3`$ and $`x=2`$, gives a pair for $`\frac52q^2`$, because $`3q^2+b_wq-qb_v=\frac52q^2=2q^2+b_vq-qb_w`$.
- **Induction on the exponent.** From a pair for $`10^k`$ the factors $`1`$ and $`2`$ give pairs for $`10^{2k}`$ and $`2\cdot10^{2k}`$; from a pair for $`2\cdot10^k`$ the factors $`\frac52`$ and $`5`$ give pairs for $`10^{2k+1}`$ and $`2\cdot10^{2k+1}`$. Seven base pairs, for $`2\cdot10^3`$, $`10^4`$, $`2\cdot10^4`$, $`10^5`$, $`2\cdot10^5`$, $`10^6`$, $`2\cdot10^6`$, start the induction. They were found by a computer search over a list of numerators; the proof uses only the words, whose matrices are multiplied.

For example, the base pair for $`2000`$ is $`w=41521413`$, $`v=12225531`$, with $`M(w)=\begin{pmatrix}2000&523\\413&108\end{pmatrix}`$ and $`M(v)=\begin{pmatrix}2000&1523\\1413&1076\end{pmatrix}`$: the numerators $`413`$ and $`1413`$ differ by $`1000`$, and $`413/2000=[0;4,1,5,2,1,4,1,3]`$. The fold with $`\frac52`$ gives denominators $`3\cdot2000^2+523\cdot2000-2000\cdot1523=10^7`$, which covers the exponent $`7`$.

## Formal verification

Lean defines the partial quotients by the Euclidean algorithm and proves Theorems 1 and 2 literally: for every $`n\ge1`$ (respectively $`n\ge0`$) some $`a<q`$ coprime to $`q=10^n`$ ($`q=2\cdot10^n`$) has all partial quotients at most $`5`$. It also proves the lemmas on words and matrices, the entries of a fold, the folding identities, the pair lemma with the factors $`1`$ to $`5`$ and $`\frac52`$, the seven base pairs by multiplying their matrices in the kernel, and the induction. The statements about the literature lie outside Lean. Cited: the known cases of the strong form as listed by Dubno, the theorem of Shulga, the algorithm of Dubno and the exponents of Komatsu. Cited, not read: the results of Niederreiter (as named by Dubno and by Shulga), of Yodphotong and Laohakosol (as named by Dubno), and of Ayadi and Komatsu for bases up to $`100`$ (after a secondary source, Ayadi, Kalia and Saadaoui, Le Matematiche 79 (2024)).

[Every power of ten](lean/ZarembaTen/Main.lean#L38 "ZarembaTen.main") · [Every double of a power of ten](lean/ZarembaTen/Main.lean#L50 "ZarembaTen.main_double") · [Pairs for all exponents from four on](lean/ZarembaTen/Main.lean#L10 "ZarembaTen.pairs") · [The base pair for 2000](lean/ZarembaTen/Certificates.lean#L12 "ZarembaTen.pair_2000")

[Guide](GUIDE.pdf) · [Research note](zaremba-powers-of-ten.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ZarembaTen`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
