# A common clock policy for two horizons in the Big Match

In the signed Big Match, a player may stop once and freeze the payoff. A clock policy can condition its stopping decision on the round and on play still being active. Inspired by the recall question in Hansen, Ibsen-Jensen and Neyman’s *The Big Match with a Clock and a Bit of Memory* (Mathematics of Operations Research, 2023, §5.2), the note asks what one policy can guarantee at two evaluation horizons. [Source paper](https://pure.au.dk/ws/files/421718402/The_Big_Match_with_a_Clock_and_a_Bit_of_Memory.pdf).

For $`1\le n\le m`$, write $`V_{n,m}`$ for the least worst-case average-payoff loss that one clock policy can guarantee at both horizons. The exact fixed-horizon loss profile at prescribed stopping mass gives

```math
\lim_{n\to\infty}\lim_{m\to\infty}V_{n,m}=\frac{3-\sqrt5}{2}.
```

For horizons $`1`$ and $`M\ge1`$, the optimal common guaranteed average payoff is $`-(M-1)/(3M+1)`$ even when the player can use the full history. One clock policy attains this value.

## Proof outline

1. Against a fixed clock policy, a pure opponent specifies a word of signs along the unabsorbed path. An unconditional stopping mass $`p_i`$ at round $`i`$ multiplies that sign’s contribution to later absorbed payoffs. Summing over stopping times makes expected total payoff linear in the signs. The opponent minimizes it by opposing each coefficient, so the worst loss is the sum of the absolute coefficients divided by the horizon.
2. Fix the total stopping mass $`q`$ through horizon $`n`$ and let $`F_n(q)`$ be the least possible loss. Place equal masses $`1/(n+1)`$ in successive early rounds, then a residual mass in one round. A weighted sum of the payoff coefficients supplies a matching lower bound on each linear segment of $`F_n`$. Extending a fixed prefix with equal later masses cancels the remaining coefficients at horizon $`m`$. This gives $`|V_{n,m}-B_n|\le 2n/m`$ for $`B_n=\min_{0\le q\le1}\max\{F_n(q),q\}`$.
3. The limiting comparison is between $`(1-q)^2`$ and $`q`$. Their intersection in $`[0,1]`$ gives the stated constant, with $`|B_n-(3-\sqrt5)/2|\le2/(n+1)`$. The full-history theorem for horizons $`1,M`$ separately bounds what any first-round hazard can guarantee and constructs a clock policy attaining the bound.

## Formal scope

Lean checks the reduction to sign words, the stopping-mass profile, both limits, attainment and the full-history value. The source’s countdown policy supplies the fixed-horizon starting point. The two-horizon result permits the opposing player to best-respond at each horizon and the common policy to depend on the pair. The original growing-suffix recall question concerns a different class of policies.

[Optimal guarantee over full-history policies in Lean](lean/BigMatchHorizons/History.lean#L202) · [Finite two-horizon error bound](lean/BigMatchHorizons/TwoHorizons.lean#L247) · [Outer limit of the loss](lean/BigMatchHorizons/TwoHorizons.lean#L414)

[Guide](GUIDE.pdf) · [Research note](big-match-two-horizons.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
