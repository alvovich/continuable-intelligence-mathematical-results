import RealAlgebraicEffective.Reification

/-! # The exact represented input-to-verdict boundary

For a quantifier-free displayed condition the procedure returns its correct Boolean value.
For a remaining real quantifier it returns `none`. No theorem below claims that the semantic
QE choice has become executable, or that an abstract algebraic real carries encoded arithmetic.
-/

namespace RealAlgebraicEffective

open LeanEval.ProgramVerification.RealClosedFieldQE

namespace FormulaCode

variable {A : Type*} [CommRing A] [LinearOrder A] {n : ℕ}

/-- Evaluate finite exact input data by the existing syntax, returning `none` for quantifiers. -/
noncomputable def evaluate (p : FormulaCode A n) (x : Fin n → A) : Option Bool :=
  evalFormula (tableEnvironment p.coefficients x) (p.formula p.coefficients)

theorem evaluate_isSome_iff (p : FormulaCode A n) (x : Fin n → A) :
    (p.evaluate x).isSome = true ↔ (p.formula p.coefficients).IsQF :=
  evalFormula_isSome_iff _ _

/-- Actual finite coefficient operations suffice after real quantifiers have been eliminated. -/
theorem evaluate_correct [Algebra A ℝ] (he : StrictMono (algebraMap A ℝ))
    (p : FormulaCode A n) (hq : (p.formula p.coefficients).IsQF) (x : Fin n → A) :
    p.evaluate x = some true ↔ p.meaning.Holds (fun i => algebraMap A ℝ (x i)) := by
  rw [evaluate, evalFormula_correct (algebraMap A ℝ) he _ _ hq, tableEnvironment_map]
  exact p.formula_correct p.coefficients (fun _ h => h) _

theorem evaluate_false_correct [Algebra A ℝ] (he : StrictMono (algebraMap A ℝ))
    (p : FormulaCode A n) (hq : (p.formula p.coefficients).IsQF) (x : Fin n → A) :
    p.evaluate x = some false ↔ ¬ p.meaning.Holds (fun i => algebraMap A ℝ (x i)) := by
  have hc := p.evaluate_correct he hq x
  have hs := (p.evaluate_isSome_iff x).mpr hq
  cases hv : p.evaluate x with
  | none => simp [hv] at hs
  | some b => cases b <;> simp_all

/-- The closed case has no free-variable input and no arbitrary real-number operation. -/
noncomputable def evaluateClosed (p : FormulaCode A 0) : Option Bool := p.evaluate Fin.elim0

theorem evaluateClosed_correct [Algebra A ℝ] (he : StrictMono (algebraMap A ℝ))
    (p : FormulaCode A 0) (hq : (p.formula p.coefficients).IsQF) :
    p.evaluateClosed = some true ↔ p.meaning.Holds Fin.elim0 := by
  have hzero : (fun i : Fin 0 => algebraMap A ℝ (Fin.elim0 i)) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  simpa only [evaluateClosed, hzero] using p.evaluate_correct he hq Fin.elim0

end FormulaCode
end RealAlgebraicEffective
