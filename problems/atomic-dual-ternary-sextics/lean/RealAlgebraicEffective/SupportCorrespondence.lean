import RealAlgebraicEffective.ExecutableSupport

/-! # Exact correspondence with the accepted parametric polynomial

The bound below is derived from the actual syntax being interpreted. It only constructs
an adequate finite context for Lean's existing normalization theorem; it is not a search limit.
-/

namespace RealAlgebraicEffective.ExecutableSupport
open Lean.Grind.CommRing
open LeanEval.ProgramVerification.RealClosedFieldQE
open SymbolicNormalForm

/-- Derived finite context bound for arbitrary monomial data. -/
noncomputable def monArity : Mon → ℕ
  | .unit => 0
  | .mult p m => max (p.x + 1) (monArity m)

/-- Derived finite context bound for arbitrary polynomial data. -/
noncomputable def polyArity : Poly → ℕ
  | .num _ => 0
  | .add _ m p => max (monArity m) (polyArity p)

theorem variable_interpretation (i : ℕ) :
    MvPolynomial.optionEquivLeft ℤ ℕ (MvPolynomial.X (variableIndex i)) =
      parameterVariable i := by
  cases i <;> simp [variableIndex, parameterVariable, Submission.Helpers.termPoly]

theorem monomial_interpretation (m : Mon) (n : ℕ) (hn : monArity m ≤ n) :
    MvPolynomial.optionEquivLeft ℤ ℕ (MvPolynomial.monomial (exponents m) 1) =
      m.denote (parameterContext n) := by
  induction m with
  | unit => simp [exponents, Mon.denote, MvPolynomial.monomial_zero']
  | mult p m ih =>
    have h := max_le_iff.mp hn
    rw [exponents, add_eq, single_eq, MvPolynomial.monomial_single_add,
      map_mul, map_pow, variable_interpretation, ih h.2]
    simp only [Mon.denote, Power.denote_eq]
    congr 1
    congr 1
    exact (parameterContext_get n p.x (by omega)).symm

theorem monomial_coefficient_interpretation (m : Mon) (z : ℤ) (n : ℕ)
    (hn : monArity m ≤ n) :
    MvPolynomial.optionEquivLeft ℤ ℕ (MvPolynomial.monomial (exponents m) z) =
      z • m.denote (parameterContext n) := by
  have h : MvPolynomial.monomial (exponents m) z =
      MvPolynomial.C z * MvPolynomial.monomial (exponents m) 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h, map_mul, monomial_interpretation m n hn]
  simp [zsmul_eq_mul]

theorem interpretation_denote (p : Poly) (n : ℕ) (hn : polyArity p ≤ n) :
    interpretation p = p.denote (parameterContext n) := by
  induction p with
  | num z => simp [interpretation, Poly.denote]
  | add z m p ih =>
    have h := max_le_iff.mp hn
    unfold interpretation
    rw [polynomial_add, map_add, monomial_coefficient_interpretation m z n h.1]
    exact congrArg (_ + ·) (ih h.2)

/-- The support decoder preserves the old polynomial, including noncanonical Grind data. -/
theorem normalized_interpretation (t : Term) :
    interpretation (normalize t) = Submission.Helpers.termPoly t := by
  let n := max (arity t) (polyArity (normalize t))
  rw [interpretation_denote (normalize t) n (le_max_right _ _), normalize_denote,
    evalTerm_parameterContext t n (le_max_left _ _)]

/-- Full symbolic zero test for the existing syntax; no evaluation of free parameters occurs. -/
noncomputable def termIsZero (t : Term) : Bool := isZero (normalize t)

theorem termIsZero_iff (t : Term) : termIsZero t = true ↔ Submission.Helpers.termPoly t = 0 := by
  rw [termIsZero, isZero_interpretation_iff, normalized_interpretation]

/-- Exact symbolic degree; specialization may lower this degree, and is not assumed generic. -/
noncomputable def termDegree (t : Term) : ℕ := degree (normalize t)

theorem termDegree_eq (t : Term) : termDegree t = (Submission.Helpers.termPoly t).natDegree := by
  rw [termDegree, degree_eq, normalized_interpretation]

end RealAlgebraicEffective.ExecutableSupport
