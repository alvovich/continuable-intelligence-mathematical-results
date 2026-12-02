import RealAlgebraicEffective.SupportCorrespondence

/-! # Exact coefficient expressions in the original QE language

Coefficient extraction is a structural read of existing normalizer data, not a search through
valuations. The result is again the original `Term`; all parameters remain symbolic.
-/

namespace RealAlgebraicEffective.ExecutableSupport
open Lean.Grind.CommRing
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open SymbolicNormalForm

/-- Natural powers in the existing ring-expression language. -/
noncomputable def termPower (t : Term) : ℕ → Term
  | 0 => .const 1
  | n + 1 => .mul (termPower t n) t

theorem termPower_correct (t : Term) (n : ℕ) :
    termPoly (termPower t n) = termPoly t ^ n := by
  induction n with
  | zero => simp [termPower, termPoly]
  | succ n ih => simp only [termPower, termPoly, ih, pow_succ]

/-- Remove only the distinguished variable from a monomial. -/
noncomputable def parameterTerm : Mon → Term
  | .unit => .const 1
  | .mult p m =>
    if p.x = 0 then parameterTerm m
    else .mul (termPower (.var p.x) p.k) (parameterTerm m)

/-- Mathematical coefficient interpretation, not a data producer. -/
noncomputable def parameterCoefficient : Mon → Coeff
  | .unit => 1
  | .mult p m =>
    if p.x = 0 then parameterCoefficient m
    else MvPolynomial.X (p.x - 1) ^ p.k * parameterCoefficient m

theorem parameterTerm_correct (m : Mon) :
    termPoly (parameterTerm m) = Polynomial.C (parameterCoefficient m) := by
  induction m with
  | unit => simp [parameterTerm, termPoly, parameterCoefficient]
  | mult p m ih =>
    cases hx : p.x with
    | zero => simp [parameterTerm, parameterCoefficient, hx, ih]
    | succ i =>
      simp only [parameterTerm, hx, Nat.add_one_ne_zero, if_false,
        parameterCoefficient, Nat.succ_sub_one, termPoly, termPower_correct, ih,
        map_mul, map_pow]

theorem monomial_split (m : Mon) :
    MvPolynomial.optionEquivLeft ℤ ℕ (MvPolynomial.monomial (exponents m) 1) =
      Polynomial.C (parameterCoefficient m) * Polynomial.X ^ ((exponents m) none) := by
  induction m with
  | unit => simp [exponents, parameterCoefficient, MvPolynomial.monomial_zero']
  | mult p m ih =>
    rw [exponents, add_eq, single_eq, MvPolynomial.monomial_single_add,
      map_mul, map_pow, variable_interpretation, ih]
    cases hx : p.x with
    | zero =>
      simp only [parameterCoefficient, hx, if_true, parameterVariable, termPoly,
        Finsupp.add_apply, variableIndex, Finsupp.single_eq_same]
      rw [pow_add]
      ring
    | succ i =>
      simp [parameterCoefficient, hx, parameterVariable, termPoly,
        variableIndex, map_mul, map_pow, mul_assoc]

theorem interpreted_monomial_coefficient (m : Mon) (z : ℤ) (k : ℕ) :
    (MvPolynomial.optionEquivLeft ℤ ℕ (MvPolynomial.monomial (exponents m) z)).coeff k =
      if (exponents m) none = k then MvPolynomial.C z * parameterCoefficient m else 0 := by
  have h : MvPolynomial.monomial (exponents m) z =
      MvPolynomial.C z * MvPolynomial.monomial (exponents m) 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h, map_mul, monomial_split, MvPolynomial.optionEquivLeft_C]
  rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Extract a coefficient as an expression, summing exactly the existing terms of that degree. -/
noncomputable def coefficientTerm (k : ℕ) : Poly → Term
  | .num z => if k = 0 then .const z else .const 0
  | .add z m p =>
    if (exponents m) none = k
    then .add (.mul (.const z) (parameterTerm m)) (coefficientTerm k p)
    else coefficientTerm k p

theorem coefficientTerm_correct (k : ℕ) (p : Poly) :
    termPoly (coefficientTerm k p) = Polynomial.C ((interpretation p).coeff k) := by
  induction p with
  | num z =>
    simp only [interpretation, polynomial_num, MvPolynomial.optionEquivLeft_C,
      Polynomial.coeff_C]
    by_cases h : k = 0 <;> simp [coefficientTerm, termPoly, h]
  | add z m p ih =>
    unfold interpretation
    rw [polynomial_add, map_add, Polynomial.coeff_add, interpreted_monomial_coefficient,
      map_add]
    simp only [coefficientTerm]
    split_ifs with h
    · simp only [termPoly, parameterTerm_correct, ih, map_mul]
      rfl
    · simp only [map_zero, zero_add]
      exact ih

/-- The exact leading coefficient in the original language, with no division. -/
noncomputable def leadingTerm (t : Term) : Term := coefficientTerm (termDegree t) (normalize t)

theorem leadingTerm_correct (t : Term) :
    termPoly (leadingTerm t) = Polynomial.C (termPoly t).leadingCoeff := by
  rw [leadingTerm, coefficientTerm_correct, normalized_interpretation, termDegree_eq]
  rfl

end RealAlgebraicEffective.ExecutableSupport
