# Sharp sizes of coatom-fiber certificates in union-closed families

Pulaj and Wood study local half-frequency guarantees in *Local configurations in union-closed families* (Experimental Mathematics, 2025, §6). This note determines exactly when the coatom-fiber construction defeats the guarantee on a prescribed core and how many outside points that construction requires. [Source paper](https://arxiv.org/abs/2301.01331v2).

Let the core have $`n`$ points, with $`m\ge2`$ outside points and prescribed block sizes $`1\le d_j\lt n`$. A certificate in which every core point occurs in fewer than half of the family’s members exists exactly when

```math
\sum_{j=1}^{m}d_j\le n\left\lfloor\frac{m-1}{2}\right\rfloor .
```

If each block must have at least $`d\ge1`$ points and $`2d\lt n`$, the least possible number of outside points in this construction is $`2\lfloor(d-1)/(n-2d)\rfloor+3`$. The proof realizes the required block sizes while balancing their incidences across the core.

## Proof outline

1. Write $`X`$ for the core and $`Y`$ for the outside points. Above the empty outside set allow core traces $`\emptyset,X`$. Above $`Y\setminus\{j\}`$ allow the chain $`\emptyset,D_j,X`$. Above all of $`Y`$ allow every subset of $`X`$. These choices are union-closed because the union of two distinct outside coatoms is $`Y`$. The family has $`2+3m+2^n`$ members.
2. A core point $`x`$ belongs to the base copy of $`X`$, to $`m`$ coatom copies of $`X`$, to each block containing $`x`$, and to half the full fiber. Writing $`r_x`$ for the number of blocks containing $`x`$, strict frequency below half is equivalent to $`r_x\le\lfloor(m-1)/2\rfloor`$. Summing over $`x`$ gives necessity. For sufficiency, place the blocks consecutively on a cyclic list of the $`n`$ core points. No block repeats a point, and each core point is used at most $`\lceil(\sum_j d_j)/n\rceil`$ times.
3. With block sizes bounded below by $`d`$, equal blocks attain the minimum allowable total incidence. Put $`g=n-2d\gt 0`$. The optimum has $`m=2\lceil d/g\rceil+1`$, equivalent to the floor expression above. Three outside points suffice exactly when $`3d\le n`$. For $`(n,d)=(10,2)`$ this gives a family of $`1035`$ members. For $`(9,4)`$ the minimum is nine outside points.

## Formal scope

Lean checks actual union closure, traces, frequencies, the optimal incidence construction and the stated minima. The note also uses the general weighting theorem of Pulaj and Wood. Lean proves the reduction of that test for this seed and its cutoff $`2d\ge n`$. The minimized quantities refer to coatom-fiber families. The outside points satisfy the ordinary half-frequency conclusion, while the failure certified here concerns the specified core.

[Certificate criterion for prescribed block sizes in Lean](lean/FranklCoatom/VariableSizes.lean#L28) · [Lower bound for the number of outside points](lean/FranklCoatom/Optimality.lean#L107)

[Guide](GUIDE.pdf) · [Research note](coatom-fiber-certificates.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Check the proof

With Elan and Git installed, run from this problem’s directory. Lake uses the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
cd lean
lake build
```
