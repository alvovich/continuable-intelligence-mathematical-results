import RealAlgebraicEffective.CompiledSyntax
import RealAlgebraicEffective.Reification

/-! # Exact coefficient-table syntax with construction-derived executable folds

The old finite PolynomialCode and FormulaCode remain the semantic carriers. Constructors store
the existing coefficient table and its term/formula fold as executable data. No conversion is
selected from an existence proof; every source constructor has an ordinary constructor here.
-/

namespace RealAlgebraicEffective.CompiledInput
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax

/-- Polynomial input with its exact inherited table and represented-term producer. -/
structure PolynomialInput (A : Type*) [DecidableEq A] (n : ℕ) where
  raw : PolynomialCode A n
  coefficients : List A
  coefficients_correct : coefficients = raw.coefficients
  term : List A → TermData
  term_correct : ∀ C, (term C).raw = raw.term C

namespace PolynomialInput
variable {A : Type*} [DecidableEq A] {n : ℕ}

def coeff (a : A) : PolynomialInput A n where
  raw := .coeff a
  coefficients := [a]
  coefficients_correct := rfl
  term C := .var (n + C.idxOf a)
  term_correct _ := rfl

def var (i : Fin n) : PolynomialInput A n where
  raw := .var i
  coefficients := []
  coefficients_correct := rfl
  term _ := .var i.val
  term_correct _ := rfl

def add (p q : PolynomialInput A n) : PolynomialInput A n where
  raw := .add p.raw q.raw
  coefficients := p.coefficients ++ q.coefficients
  coefficients_correct := congrArg₂ List.append p.coefficients_correct q.coefficients_correct
  term C := .add (p.term C) (q.term C)
  term_correct C := congrArg₂ Term.add (p.term_correct C) (q.term_correct C)

def mul (p q : PolynomialInput A n) : PolynomialInput A n where
  raw := .mul p.raw q.raw
  coefficients := p.coefficients ++ q.coefficients
  coefficients_correct := congrArg₂ List.append p.coefficients_correct q.coefficients_correct
  term C := .mul (p.term C) (q.term C)
  term_correct C := congrArg₂ Term.mul (p.term_correct C) (q.term_correct C)

def neg (p : PolynomialInput A n) : PolynomialInput A n where
  raw := .neg p.raw
  coefficients := p.coefficients
  coefficients_correct := p.coefficients_correct
  term C := .neg (p.term C)
  term_correct C := congrArg Term.neg (p.term_correct C)

/-- All original polynomial inputs are represented; this is coverage, not a runtime converter. -/
theorem exists_raw (p : PolynomialCode A n) : ∃ d : PolynomialInput A n, d.raw = p := by
  induction p with
  | coeff a => exact ⟨coeff a, rfl⟩
  | var i => exact ⟨var i, rfl⟩
  | add p q hp hq =>
    obtain ⟨dp, rfl⟩ := hp
    obtain ⟨dq, rfl⟩ := hq
    exact ⟨add dp dq, rfl⟩
  | mul p q hp hq =>
    obtain ⟨dp, rfl⟩ := hp
    obtain ⟨dq, rfl⟩ := hq
    exact ⟨mul dp dq, rfl⟩
  | neg p hp =>
    obtain ⟨dp, rfl⟩ := hp
    exact ⟨neg dp, rfl⟩

def reify (p : PolynomialInput A n) : List A × TermData :=
  (p.coefficients, p.term p.coefficients)

theorem reify_raw (p : PolynomialInput A n) :
    (p.reify.1, p.reify.2.raw) = p.raw.reify := by
  simp only [reify, p.term_correct, p.coefficients_correct, PolynomialCode.reify]

end PolynomialInput

/-- Full quantified input with the original coefficient table and executable formula fold. -/
structure FormulaInput (A : Type*) [DecidableEq A] (n : ℕ) where
  raw : FormulaCode A n
  coefficients : List A
  coefficients_correct : coefficients = raw.coefficients
  formula : List A → FormulaData
  formula_correct : ∀ C, (formula C).raw = raw.formula C

namespace FormulaInput
variable {A : Type*} [DecidableEq A] {n : ℕ}

def lt (p : PolynomialInput A n) : FormulaInput A n where
  raw := .lt p.raw
  coefficients := p.coefficients
  coefficients_correct := p.coefficients_correct
  formula C := .lt (p.term C) (.const 0)
  formula_correct C := congrArg (fun t => Formula.lt t (.const 0)) (p.term_correct C)

def eq (p : PolynomialInput A n) : FormulaInput A n where
  raw := .eq p.raw
  coefficients := p.coefficients
  coefficients_correct := p.coefficients_correct
  formula C := .eq (p.term C) (.const 0)
  formula_correct C := congrArg (fun t => Formula.eq t (.const 0)) (p.term_correct C)

def fals : FormulaInput A n where
  raw := .fals
  coefficients := []
  coefficients_correct := rfl
  formula _ := .fals
  formula_correct _ := rfl

def imp (p q : FormulaInput A n) : FormulaInput A n where
  raw := .imp p.raw q.raw
  coefficients := p.coefficients ++ q.coefficients
  coefficients_correct := congrArg₂ List.append p.coefficients_correct q.coefficients_correct
  formula C := .imp (p.formula C) (q.formula C)
  formula_correct C := congrArg₂ Formula.imp (p.formula_correct C) (q.formula_correct C)

def all (p : FormulaInput A (n + 1)) : FormulaInput A n where
  raw := .all p.raw
  coefficients := p.coefficients
  coefficients_correct := p.coefficients_correct
  formula C := .all (p.formula C)
  formula_correct C := congrArg Formula.all (p.formula_correct C)

/-- Every original quantified input is represented, with all free and bound coordinates intact. -/
theorem exists_raw (p : FormulaCode A n) : ∃ d : FormulaInput A n, d.raw = p := by
  induction p with
  | lt p =>
    obtain ⟨d, rfl⟩ := PolynomialInput.exists_raw p
    exact ⟨lt d, rfl⟩
  | eq p =>
    obtain ⟨d, rfl⟩ := PolynomialInput.exists_raw p
    exact ⟨eq d, rfl⟩
  | fals => exact ⟨fals, rfl⟩
  | imp p q hp hq =>
    obtain ⟨dp, rfl⟩ := hp
    obtain ⟨dq, rfl⟩ := hq
    exact ⟨imp dp dq, rfl⟩
  | all p hp =>
    obtain ⟨dp, rfl⟩ := hp
    exact ⟨all dp, rfl⟩

def reify (p : FormulaInput A n) : List A × FormulaData :=
  (p.coefficients, p.formula p.coefficients)

theorem reify_raw (p : FormulaInput A n) :
    (p.reify.1, p.reify.2.raw) = p.raw.reify := by
  simp only [reify, p.formula_correct, p.coefficients_correct, FormulaCode.reify]

end FormulaInput
end RealAlgebraicEffective.CompiledInput
