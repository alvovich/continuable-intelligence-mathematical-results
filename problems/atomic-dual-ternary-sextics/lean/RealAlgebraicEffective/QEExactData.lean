import RealAlgebraicEffective.QuantifierData
import RealAlgebraicEffective.Reification

/-! # Exact input coefficient tables with data-returning elimination

Coefficients remain in their original carrier. Real parameters are never inspected by the
producer; only the declared finite representation and its decidable equality are used.
-/

namespace RealAlgebraicEffective
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicQE

namespace FormulaCode
variable {A : Type*} {n : ℕ}

/-- Original coefficient table plus an actual quantifier-free formula. -/
noncomputable def eliminateData [DecidableEq A] (p : FormulaCode A n) : List A × Formula :=
  (p.coefficients, ExecutableQE.eliminate (p.formula p.coefficients))

theorem eliminateData_isQF [DecidableEq A] (p : FormulaCode A n) : p.eliminateData.2.IsQF :=
  ExecutableQE.eliminate_isQF _

theorem eliminateData_coefficients [DecidableEq A] (p : FormulaCode A n) :
    p.eliminateData.1 = p.coefficients := rfl

theorem eliminateData_correct [DecidableEq A] [CommRing A] [Algebra A ℝ]
    (p : FormulaCode A n) (x : Fin n → ℝ) :
    p.eliminateData.2.Holds (tableEnvironment (p.eliminateData.1.map (algebraMap A ℝ)) x) ↔
      p.meaning.Holds x :=
  (ExecutableQE.eliminate_holds _ _).trans
    (p.formula_correct p.coefficients (fun _ h => h) x)

/-- Executable Boolean evaluation is total after elimination on the exact input carrier. -/
noncomputable def decideExact [Ring A] [LinearOrder A]
    (p : FormulaCode A n) (x : Fin n → A) : Option Bool :=
  evalFormula (tableEnvironment p.eliminateData.1 x) p.eliminateData.2

theorem decideExact_isSome [Ring A] [LinearOrder A]
    (p : FormulaCode A n) (x : Fin n → A) : (p.decideExact x).isSome = true :=
  (evalFormula_isSome_iff _ _).mpr p.eliminateData_isQF

theorem decideExact_correct [CommRing A] [LinearOrder A] [Algebra A ℝ]
    (he : StrictMono (algebraMap A ℝ)) (p : FormulaCode A n) (x : Fin n → A) :
    p.decideExact x = some true ↔ p.meaning.Holds (algebraMap A ℝ ∘ x) := by
  rw [decideExact, evalFormula_correct (algebraMap A ℝ) he _ _ p.eliminateData_isQF,
    tableEnvironment_map]
  exact p.eliminateData_correct _

end FormulaCode
end RealAlgebraicEffective
