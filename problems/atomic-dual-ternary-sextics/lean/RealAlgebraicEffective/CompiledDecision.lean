import RealAlgebraicEffective.CompiledElimination
import RealAlgebraicEffective.CompiledInput
import RealAlgebraicEffective.QEExactData
import RealAlgebraicEffective.SourceEvaluation

/-! # Exact represented input, elimination output and Boolean decision

The coefficient table is unchanged. The producer returns a represented quantifier-free formula;
its equation with the previous producer transfers all free-real-parameter semantics. Evaluation
uses the declared exact ordered coefficient carrier. Encoded algebraic samples are separate.
-/

namespace RealAlgebraicEffective.CompiledInput.FormulaInput
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax
variable {A : Type*} {n : ℕ}

/-- The original coefficient table and the fully computed represented elimination result. -/
def eliminateData [DecidableEq A] (p : FormulaInput A n) : List A × FormulaData :=
  (p.coefficients, CompiledElimination.eliminate (p.formula p.coefficients))

theorem eliminateData_raw [DecidableEq A] (p : FormulaInput A n) :
    (p.eliminateData.1, p.eliminateData.2.raw) = p.raw.eliminateData := by
  simp only [eliminateData, CompiledElimination.eliminate_raw, p.formula_correct,
    p.coefficients_correct, FormulaCode.eliminateData]

theorem eliminateData_isQF [DecidableEq A] (p : FormulaInput A n) :
    p.eliminateData.2.raw.IsQF := CompiledElimination.eliminate_isQF _

theorem eliminateData_correct [DecidableEq A] [CommRing A] [Algebra A ℝ]
    (p : FormulaInput A n) (x : Fin n → ℝ) :
    p.eliminateData.2.raw.Holds
        (tableEnvironment (p.eliminateData.1.map (algebraMap A ℝ)) x) ↔
      p.raw.meaning.Holds x := by
  have h := p.eliminateData_raw
  have hc := congrArg Prod.fst h
  have hf := congrArg Prod.snd h
  change p.eliminateData.1 = p.raw.eliminateData.1 at hc
  change p.eliminateData.2.raw = p.raw.eliminateData.2 at hf
  rw [hc, hf]
  exact p.raw.eliminateData_correct x

/-- Total exact decision after data-returning elimination, including quantified input. -/
def decideExact [Ring A] [LinearOrder A]
    (p : FormulaInput A n) (x : Fin n → A) : Option Bool :=
  evalFormulaData (tableEnvironment p.eliminateData.1 x) p.eliminateData.2

theorem decideExact_eq [Ring A] [LinearOrder A]
    (p : FormulaInput A n) (x : Fin n → A) : p.decideExact x = p.raw.decideExact x := by
  rw [decideExact, evalFormulaData_eq]
  have h := p.eliminateData_raw
  have hc := congrArg Prod.fst h
  have hf := congrArg Prod.snd h
  change p.eliminateData.1 = p.raw.eliminateData.1 at hc
  change p.eliminateData.2.raw = p.raw.eliminateData.2 at hf
  rw [hc, hf]
  rfl

theorem decideExact_isSome [Ring A] [LinearOrder A]
    (p : FormulaInput A n) (x : Fin n → A) : (p.decideExact x).isSome = true := by
  rw [decideExact_eq]
  exact p.raw.decideExact_isSome x

theorem decideExact_correct [CommRing A] [LinearOrder A] [Algebra A ℝ]
    (he : StrictMono (algebraMap A ℝ)) (p : FormulaInput A n) (x : Fin n → A) :
    p.decideExact x = some true ↔ p.raw.meaning.Holds (algebraMap A ℝ ∘ x) := by
  rw [decideExact_eq]
  exact p.raw.decideExact_correct he x

theorem decideExact_false_correct [CommRing A] [LinearOrder A] [Algebra A ℝ]
    (he : StrictMono (algebraMap A ℝ)) (p : FormulaInput A n) (x : Fin n → A) :
    p.decideExact x = some false ↔ ¬ p.raw.meaning.Holds (algebraMap A ℝ ∘ x) := by
  have ht := p.decideExact_correct he x
  have hs := p.decideExact_isSome x
  cases hv : p.decideExact x with
  | none => simp [hv] at hs
  | some b => cases b <;> simp_all

/-- The original partial source evaluator, retained as the pre-elimination boundary. -/
def evaluate [CommRing A] [LinearOrder A]
    (p : FormulaInput A n) (x : Fin n → A) : Option Bool :=
  evalFormulaData (tableEnvironment p.coefficients x) (p.formula p.coefficients)

theorem evaluate_eq [CommRing A] [LinearOrder A]
    (p : FormulaInput A n) (x : Fin n → A) : p.evaluate x = p.raw.evaluate x := by
  simp only [evaluate, evalFormulaData_eq, p.formula_correct, p.coefficients_correct,
    FormulaCode.evaluate]

def decideClosed [Ring A] [LinearOrder A] (p : FormulaInput A 0) : Option Bool :=
  p.decideExact Fin.elim0

theorem decideClosed_correct [CommRing A] [LinearOrder A] [Algebra A ℝ]
    (he : StrictMono (algebraMap A ℝ)) (p : FormulaInput A 0) :
    p.decideClosed = some true ↔ p.raw.meaning.Holds Fin.elim0 := by
  have hz : algebraMap A ℝ ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  simpa only [decideClosed, hz] using p.decideExact_correct he Fin.elim0

end RealAlgebraicEffective.CompiledInput.FormulaInput
