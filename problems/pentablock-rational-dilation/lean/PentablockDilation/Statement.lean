import Mathlib

/-!
# Rational dilation on the pentablock: the question

The question is asked in S. Pal and N. Tomar, *Operators associated with the pentablock and their
relations with biball and symmetrized bidisc*, arXiv:2309.15080v3: "Still it is unknown if every
`ℙ`-contraction dilates to a `ℙ`-isometry" (Introduction) and "it is unclear at this point if it
[rational dilation] succeeds on the pentablock" (last section).

That paper is quoted as `[PT]`. The definitions are written for a set `Ω ⊆ ℂᵈ` and used for the
pentablock, `d = 3`, with the coordinates `(a, s, p)` numbered `0, 1, 2`.
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator ComplexConjugate
open Set

namespace PentablockDilation

universe u v w

/-! ## Polynomials of a tuple of operators -/

section Tuple

variable {d : ℕ} {A : Type u} [Ring A] [Algebra ℂ A]

/-- The monomial `T₀ ^ α₀ * T₁ ^ α₁ * ⋯`, in this order. For commuting operators the order does not
matter; no commutativity is needed to write it down. -/
noncomputable def monomialAt (T : Fin d → A) (α : Fin d → ℕ) : A :=
  (List.ofFn fun i => T i ^ α i).prod

/-- The value `p(T)` of a polynomial `p ∈ ℂ[z₁, …, z_d]` at a tuple `T`. It is the algebra
homomorphism `z_i ↦ T_i` when the entries commute (`polyEval_mul`, `polyEval_eq_aeval`). -/
noncomputable def polyEval (T : Fin d → A) (p : MvPolynomial (Fin d) ℂ) : A :=
  ∑ α ∈ p.support, p.coeff α • monomialAt T α

end Tuple

/-! ## Spectral sets -/

section Operators

variable {d : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `X` is a spectral set for `T` ([PT], Definition 1.1): von Neumann's inequality
`‖p(T)‖ ≤ sup {|p(z)| : z ∈ X}` holds for every polynomial `p`. The supremum is written through
its upper bounds `C`, so no value of `sSup` outside its domain is used. -/
def IsSpectralSet (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ (p : MvPolynomial (Fin d) ℂ) (C : ℝ),
    (∀ z ∈ X, ‖MvPolynomial.eval z p‖ ≤ C) → ‖polyEval T p‖ ≤ C

/-- The stronger classical reading of "spectral set": for every rational function `p / q` whose
denominator has no zero on `X`, the operator `q(T)` is invertible and
`‖p(T) q(T)⁻¹‖ ≤ sup {|p(z) / q(z)| : z ∈ X}`. With `q = 1` this is `IsSpectralSet`. Invertibility
of `q(T)` for all such `q` is the form in which the condition "the joint spectrum of `T` lies in
`X`" enters the rational calculus. -/
def IsRationalSpectralSet (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ (p q : MvPolynomial (Fin d) ℂ), (∀ z ∈ X, MvPolynomial.eval z q ≠ 0) →
    IsUnit (polyEval T q) ∧ ∀ C : ℝ,
      (∀ z ∈ X, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ ≤ C) →
        ‖polyEval T p * Ring.inverse (polyEval T q)‖ ≤ C

/-- An `Ω`-contraction ([PT], Definition 1.1): a commuting tuple for which the closure of `Ω` is a
spectral set. -/
def IsContractionOf (Ω : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ i j, Commute (T i) (T j)) ∧ IsSpectralSet (closure Ω) T

/-! ## The distinguished boundary -/

/-- `B` is a closed boundary of `Ω`: a closed subset of the closure of `Ω` on which every function
analytic in `Ω` and continuous on the closure attains its maximum modulus. -/
def IsClosedBoundary (Ω B : Set (Fin d → ℂ)) : Prop :=
  IsClosed B ∧ B ⊆ closure Ω ∧
    ∀ f : (Fin d → ℂ) → ℂ, DiffContOnCl ℂ f Ω → ∃ z ∈ B, ∀ x ∈ closure Ω, ‖f x‖ ≤ ‖f z‖

/-- The distinguished boundary ([PT], Section 1): "the smallest closed subset `bΩ` of `Ω̄` such that
every function that is analytic in `Ω` and continuous on `Ω̄` attains its maximum modulus on `bΩ`".
The smallest one is the intersection of all. That the intersection is itself a closed boundary of
the pentablock, hence the smallest one, is `isLeast_distinguishedBoundary_pentablock`. -/
def distinguishedBoundary (Ω : Set (Fin d → ℂ)) : Set (Fin d → ℂ) :=
  ⋂₀ {B | IsClosedBoundary Ω B}

/-! ## Normal tuples, isometries, dilations -/

/-- The joint spectrum of a tuple relative to the algebra of all bounded operators:
`λ` with no `B₁, …, B_d` such that `∑ (N_i - λ_i) B_i = 1`.

It is contained in the joint spectrum relative to any algebra of operators that contains the
tuple (`jointSpectrum_subset_jointSpectrumIn`), in particular in the polynomial joint spectrum of
[PT], Section 1. For commuting normal operators it equals the one relative to the `C*`-algebra they
generate (`jointSpectrum_eq_jointSpectrumIn_star`), the set `σ` with `C*(N) ≅ C(σ)` which the proof
of [PT], Theorem 4.2 uses. The polynomial joint spectrum itself is larger, and read
literally in the definition of a unitary it leaves no dilation even for the zero triple
(`zero_no_dilation_polynomial_reading`). The smaller set is taken here: it admits every unitary of
the literal reading and the zero triple dilates (`hasIsometricDilation_zero`). -/
def jointSpectrum (N : Fin d → (H →L[ℂ] H)) : Set (Fin d → ℂ) :=
  {l | ∀ B : Fin d → (H →L[ℂ] H), ∑ i, (N i - l i • 1) * B i ≠ 1}

/-- A commuting tuple of normal operators with joint spectrum in `X`. -/
def IsNormalTupleIn (X : Set (Fin d → ℂ)) (N : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ i j, Commute (N i) (N j)) ∧ (∀ i, IsStarNormal (N i)) ∧ jointSpectrum N ⊆ X

/-- An `Ω`-unitary ([PT], Definition 1.2 (i)): commuting normal operators with joint spectrum in the
distinguished boundary. -/
def IsUnitaryOf (Ω : Set (Fin d → ℂ)) (N : Fin d → (H →L[ℂ] H)) : Prop :=
  IsNormalTupleIn (distinguishedBoundary Ω) N

/-- `V` is the restriction to a joint invariant subspace of a commuting normal tuple with joint
spectrum in `X`. The larger space lies in the universe `w`; the inclusion `H ⊆ L` is an isometric
embedding `e` intertwining `V` with `N`. -/
def IsSubnormalIn (X : Set (Fin d → ℂ)) (V : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (L : Type w) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
    (e : H →ₗᵢ[ℂ] L) (N : Fin d → (L →L[ℂ] L)),
    IsNormalTupleIn X N ∧ ∀ i x, N i (e x) = e (V i x)

/-- An `Ω`-isometry ([PT], Definition 1.2 (ii)): the restriction of an `Ω`-unitary to a joint
invariant subspace. -/
def IsIsometryOf (Ω : Set (Fin d → ℂ)) (V : Fin d → (H →L[ℂ] H)) : Prop :=
  IsSubnormalIn.{u, w} (distinguishedBoundary Ω) V

/-- `V` on `K` dilates `T` on `H` along the isometric embedding `j : H → K`:
`T₁^α₁ ⋯ T_d^α_d = P_H V₁^α₁ ⋯ V_d^α_d |_H` for all `α` ([PT], Definition 7.1). -/
def Dilates {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (j : H →ₗᵢ[ℂ] K) (T : Fin d → (H →L[ℂ] H)) (V : Fin d → (K →L[ℂ] K)) : Prop :=
  ∀ α : Fin d → ℕ, monomialAt T α =
    (ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L monomialAt V α ∘L
      j.toContinuousLinearMap

/-- `T` has a dilation, on some Hilbert space in the universe `v`, to a tuple which is the
restriction of a commuting normal tuple with joint spectrum in `X`, the latter in the
universe `w`. -/
def HasDilationIn (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (j : H →ₗᵢ[ℂ] K) (V : Fin d → (K →L[ℂ] K)), IsSubnormalIn.{v, w} X V ∧ Dilates j T V

/-- `T` has an `Ω`-isometric dilation ([PT], Definition 7.1). -/
def HasIsometricDilation (Ω : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (j : H →ₗᵢ[ℂ] K) (V : Fin d → (K →L[ℂ] K)), IsIsometryOf.{v, w} Ω V ∧ Dilates j T V

end Operators

/-! ## The pentablock -/

/-- `π(M) = (m₂₁, tr M, det M)`. -/
def pentaMap (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ := ![M 1 0, M.trace, M.det]

/-- The pentablock ([PT], Section 1): the image under `π` of the open unit ball of `M₂(ℂ)` for the
operator norm. Its closure is the image of the closed ball (`closure_pentablock`). -/
def pentablock : Set (Fin 3 → ℂ) := pentaMap '' {M | ‖M‖ < 1}

/-- **The answer "no".** There is a `ℙ`-contraction on the three-dimensional Hilbert space
`ℂ³ = EuclideanSpace ℂ (Fin 3)` which has no `ℙ`-isometric dilation on any Hilbert space. The
dilation space and the space of its normal extension range over two independent universes. -/
def Statement : Prop :=
  ∃ T : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
    IsContractionOf pentablock T ∧ ¬ HasIsometricDilation.{0, v, w} pentablock T

/-- The strongest form. The closed pentablock is a spectral set for `T` with respect to all rational
functions with poles off it, and `T` has no dilation at all to a restriction of a commuting normal
tuple with joint spectrum anywhere in the closed pentablock. It implies `Statement`
(`statement_of_strong`). -/
def StatementStrong : Prop :=
  ∃ T : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
    (∀ i j, Commute (T i) (T j)) ∧ IsRationalSpectralSet (closure pentablock) T ∧
      ¬ HasDilationIn.{0, v, w} (closure pentablock) T

end PentablockDilation
