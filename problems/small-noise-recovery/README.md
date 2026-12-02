# Recovery at arbitrarily small positive noise

Foucart and Liao ask whether their sufficient condition for optimal recovery from $`\ell_1`$-inaccurate data holds for all sufficiently small noise levels. One fixed four-dimensional instance violates the condition at every $`0\lt \eta\lt 1`$.

Take signals in the Euclidean unit ball, observe their first two coordinates with additive noise of $`\ell_1`$ norm at most $`\eta`$, and use the target $`Q=\mathop{\mathrm{diag}}\nolimits(\sqrt{3/2},\sqrt{5/4},1,1)`$. The directional programs select the first decoder, $`y\mapsto Q(y_1/3,y_2,0,0)`$. Its squared worst-case error is $`1+5\eta^2/4`$. Over **all** decoders the minimax squared error is $`1+\eta^2/2`$, attained by the linear map $`y\mapsto Q(y_1/3,y_2/5,0,0)`$.

Lean verifies the attained minima of both families of directional programs, the selected decoder and both exact error values. The note identifies these programs with the source's sufficient test in *Radius of information for two intersected centered hyperellipsoids and implications in optimal recovery from inaccurate data*.

## Exact certificates for the two decoders

Write the observed coordinates as $`x_1,x_2`$, and put $`a_1=3/2`$, $`a_2=5/4`$. In direction $`j`$, the zero-report lower-bound program reduces to minimizing $`c+\eta^2 d`$ with $`c,d\ge0`$, $`c\ge1`$ and $`c+d\ge a_j`$. For $`0\lt \eta\lt 1`$ the unique optimum is $`(1,a_j-1)`$. The two minima differ by $`\eta^2/4`$, so the maximizing direction is unique. For the resulting fixed decoder the directional test values are $`M_{11}=1+\eta^2/2`$ and $`M_{21}=1+5\eta^2/4`$. Their ordering violates the source condition for every positive noise level in the interval.

To bound the full noise ball, set $`t=1-1/a`$ for $`a\ge1`$. Direct expansion gives

```math
x^2+(a-1)s^2-a(x-t(x+s))^2=\frac{a-1}{a}(x+s)^2.
```

Apply this to both observed coordinates of the proposed minimax decoder. Its squared error is at most $`\lVert f\rVert^2+e_1^2/2+e_2^2/4\le1+\eta^2/2`$. Applying the same identity to the first coordinate of the selected decoder and copying the second gives its upper bound. A direction-two noise input attains that bound.

For the all-decoder lower bound, the states $`\pm(-\eta,0,\sqrt{1-\eta^2},0)`$ produce the same report zero under opposite admissible noises. For any proposed output at zero, the average of its two squared errors is at least $`1+\eta^2/2`$. This proves minimaxity even among nonlinear decoders.

## Formal scope and literature

The sufficient condition appears as (36) in the journal and (38) in the preprint. Lean checks the Euclidean model, the attained minima for the zero-report and fixed-decoder programs in both directions, the decoder errors and the all-decoder lower bound. Identifying the concrete directional programs with those in the source uses the notation correspondence set out in the note. [Journal article, §4.1](https://doi.org/10.1016/j.jco.2024.101841) · [First preprint](https://arxiv.org/abs/2401.11112v1)

[Guide](GUIDE.pdf) · [Research note](small-noise-recovery.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

[Small-noise counterexample and exact minimax error](lean/SmallNoiseRecovery/Basic.lean#L464).

The default build target is `SmallNoiseRecovery`. Elan selects Lean 4.33.1 from the supplied toolchain file, and Lake uses the dependency revisions in the manifest. With Git and Elan installed, run from this problem directory.

```sh
cd lean
lake build
```
