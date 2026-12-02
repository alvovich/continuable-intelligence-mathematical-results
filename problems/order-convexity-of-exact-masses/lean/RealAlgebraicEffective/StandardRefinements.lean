import RealAlgebraicEffective.CompiledSyntax
import RealAlgebraicEffective.QELogic

/-! # Reuse of standard compiled Nat/List owners

The first two refinements delegate the term-power and conjunction producers to the standard
natural-number recursor and list fold. The represented variants retain the derived heights needed
by the common folds.
-/

namespace RealAlgebraicEffective.CompiledSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE

/-- Same term-power producer delegated to the standard compiled natural recursor. -/
def powerRec (p : Term) : ℕ → Term := Nat.rec (.const 1) (fun _ t => .mul t p)

theorem powerRec_eq (p : Term) (n : ℕ) : powerRec p n = ExecutableSupport.termPower p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => Term.mul t p) ih

/-- Same conjunction producer delegated to the standard list fold. -/
def conjunctionFold (fs : List Formula) : Formula :=
  fs.foldr ExecutableQE.conjunction ExecutableQE.truth

theorem conjunctionFold_eq (fs : List Formula) :
    conjunctionFold fs = ExecutableQE.allFormulas fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact congrArg (ExecutableQE.conjunction f) ih

/-- Powers retain their construction-derived heights without calling the logical measure. -/
def powerData (p : TermData) : ℕ → TermData :=
  Nat.rec (TermData.const 1) (fun _ t => TermData.mul t p)

theorem powerData_raw (p : TermData) (n : ℕ) :
    (powerData p n).raw = ExecutableSupport.termPower p.raw n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => Term.mul t p.raw) ih

/-- The original derived conjunction, now preserving formula metadata. -/
def conjunctionData (a b : FormulaData) : FormulaData :=
  FormulaData.imp (FormulaData.imp a (FormulaData.imp b FormulaData.fals)) FormulaData.fals

theorem conjunctionData_raw (a b : FormulaData) :
    (conjunctionData a b).raw = ExecutableQE.conjunction a.raw b.raw := rfl

/-- Exact conjunction of the original finite list of formula data. -/
def allFormulasData (fs : List FormulaData) : FormulaData :=
  fs.foldr conjunctionData (FormulaData.imp FormulaData.fals FormulaData.fals)

theorem allFormulasData_raw (fs : List FormulaData) :
    (allFormulasData fs).raw = ExecutableQE.allFormulas (fs.map FormulaData.raw) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change ExecutableQE.conjunction f.raw (allFormulasData fs).raw = _
    rw [ih]
    rfl

end RealAlgebraicEffective.CompiledSyntax
