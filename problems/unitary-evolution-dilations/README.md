# A criterion for unitary dilation of contractive evolution families

Dahya asks whether a single fixed embedding can realize every jointly strongly continuous contractive evolution on a Hilbert space as a compression of a strongly continuous unitary evolution. The criterion below gives the exact additional continuity forced by this representation. [Source paper, §7.2](https://arxiv.org/abs/2501.16314v4)

## Result

Let $`T(t,s)`$ be a jointly strongly continuous contractive evolution family on a real or complex Hilbert space, with $`0\le s\le t\le b`$. A representation $`T(t,s)=r^*U(t,s)r`$ by one fixed isometric embedding $`r`$ and a strongly continuous unitary evolution family $`U`$ exists exactly when, for every $`0\lt c\le b`$ and every vector $`x`$, the map $`s\mapsto T(c,s)^*x`$ is norm continuous on $`[0,c]`$.

For every $`b\gt 0`$, translations and a half-line projection on $`L^2(\mathbb R)`$ give a contractive evolution family whose final-time adjoint slice is discontinuous at zero. This gives a negative answer to Dahya's existence question. Every finite-dimensional source admits a dilation. For such a source, a finite-dimensional dilation space is possible exactly when every transition is already unitary.

## Why adjoint continuity is the criterion

- **Necessity.** Strong continuity of a unitary family implies strong continuity of its adjoints. Indeed, for unitaries $`V,V_0`$, the norms of $`(V^*-V_0^*)y`$ and $`(V_0-V)V_0^*y`$ agree. Compressing with the same isometry at every time gives joint strong continuity of the adjoints of $`T`$, hence continuity of each final-time slice.
- **Build a positive kernel.** Extend $`T`$ to the full time square by reflecting across the diagonal and taking adjoints. On an ordered time grid put $`F_i=T(t_i,t_{i-1})`$. A lower bidiagonal change of variables transforms its block Gram matrix into the diagonal blocks $`I`$ and $`I-F_iF_i^*`$. Contractivity makes each block positive, so the reflected kernel factors as $`f_t^*f_s`$ for isometries into a Hilbert space $`K`$.
- **Recover a continuous unitary family.** The slice assumption gives continuity of $`f_t^*`$ on the dense span of the feature vectors $`f_sx`$. Uniform boundedness extends it to $`K`$. The Gram identity also gives continuity of $`f_t`$. On $`H\oplus K`$ the block matrix with rows $`(0,f_t^*)`$ and $`(f_t,I-f_tf_t^*)`$ is a self-adjoint unitary $`W_t`$. The products $`W_tW_s`$ compose and compress to $`T(t,s)`$.
- **Separate the two continuity conditions.** In the translation example, a translated indicator of $`[0,1]`$ gives a fixed unit vector $`v_b`$ with $`\|T(b,s)^*v_b\|=1`$ for $`s\gt 0`$ and $`T(b,0)^*v_b=0`$. The original family remains jointly strongly continuous, including at the origin.

## Formal verification

Lean verifies the Hilbert-space criterion in both directions, its equivalent joint strong-adjoint formulation and the explicit counterexample. It checks existence for finite-dimensional sources and the characterization of when the dilation space can also be finite-dimensional. The formal proof of kernel positivity uses a norm decomposition. In the research note, the bidiagonal Gram identity gives a second proof of positivity. The note also establishes continuous Banach-space and unital C*-algebra dilation results and constructs a smooth indivisible family of unitary channels that admits no continuous unitary evolution dilation in the fixed-environment model.

[Unitary dilation criterion via continuous adjoint slices](lean/UnitaryDilation/Criterion.lean#L188) · [Translation counterexample](lean/UnitaryDilation/Counterexample/Witness.lean#L153)

[Guide](GUIDE.pdf) · [Research note](unitary-evolution-dilations.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `UnitaryDilation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
