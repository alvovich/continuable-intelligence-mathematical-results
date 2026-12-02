# Sharp polynomial degree for positive adiabatic reductions

Grigoletto, Sarlette, Ticozzi and Viola describe finite-order equations for adiabatic reduction of open quantum systems (*Quantum Science and Technology* **11**, §4.3 and Appendix A.2). This note asks which polynomial degree preserves physical admissibility while matching prescribed Taylor coefficients. [Source paper](https://arxiv.org/abs/2603.11982v2)

Fix $`p\ge0`$ and degree-$`p`$ Taylor data for the injection, reduced generator and reduction map satisfying the order-$`p`$ equations. Real-analytic representatives with a completely positive trace-preserving (CPTP) injection and a generator of a CPTP semigroup for all sufficiently small $`\varepsilon\ge0`$ exist exactly when polynomial representatives of degree at most $`p+1`$ do. The equivalence also holds if the reduction map must be CPTP. When that map is unconstrained by positivity, its Taylor polynomial of degree at most $`p`$ suffices.

For every $`p\ge1`$, a reset Lindbladian of spectral gap one admits an exact analytic CPTP reduction while every trace-preserving order-$`p`$ polynomial injection of degree at most $`p`$ fails positivity for every $`\varepsilon\gt 0`$. The extra degree is therefore necessary in general. Feasibility for real algebraic data is decidable at fixed dimensions and order.

## Why one additional coefficient suffices

The order-$`p`$ data prescribe Taylor coefficients, including the intertwining and left-inverse equations to that order. Complete positivity of a channel becomes positivity of finitely many Choi matrices. For the generator the tests use off-diagonal Choi blocks and the compression of each diagonal Choi block to the subspace perpendicular to the vectorized identity. Trace preservation or trace annihilation imposes linear constraints.

If an analytic realization passes the tests on a right neighborhood, its Taylor polynomial through $`p`$ can violate each matrix inequality only by a term bounded in norm by a constant times $`\varepsilon^{p+1}`$. A trace-preserving depolarizing channel gives a strictly positive direction for the channel tests. A reset generator gives a strictly positive direction for the generator tests. Taking a sufficiently large coefficient in those directions repairs all inequalities simultaneously while retaining the linear constraints. Because coefficient $`k`$ of a composition uses only coefficients through $`k`$, every prescribed composition identity through $`p`$ survives.

To see sharpness, the reset example forces the unique degree-$`p`$ injection, evaluated at the scalar unit, to have diagonal entries $`1,0`$ and off-diagonal entries $`\varepsilon^p`$. Its determinant is $`-\varepsilon^{2p}`$. A degree-$`(p+1)`$ modification supplies a positive semidefinite matrix with the prescribed jet. For algebraic data the repaired coefficients are unknowns in a finite first-order real-algebraic sentence. Principal minors test positivity for every $`\varepsilon`$ on some right interval, so quantifier elimination decides feasibility.

## Formal scope

Lean verifies the analytic–polynomial equivalence for the physical maps, the channel and semigroup tests, the sharp reset example and the executable decision procedure. The note cites the finite-dimensional GKSL characterization for the interpretation of the compressed Choi test. The theorem concerns agreement through a prescribed order. Exact invariance of the repaired range or an exact positive left inverse requires separate identities.

[Positive polynomial realization of the prescribed jets in Lean](lean/AdiabaticPositivity/PhysicalReduction.lean#L58)

[Guide](GUIDE.pdf) · [Research note](positive-polynomial-adiabatic-reductions.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake build
```
