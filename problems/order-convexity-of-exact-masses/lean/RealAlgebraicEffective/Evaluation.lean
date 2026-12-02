import RealAlgebraicQE.Formula

/-! # Exact evaluation on a declared coefficient representation

The executable functions use only the supplied ring operations and decidable comparisons.
Their real interpretation is a specification, not an operation of the evaluator. Quantifiers
return `none`; they are never evaluated by a classical decision or a finite set of real tests.
-/

namespace RealAlgebraicEffective

open LeanEval.ProgramVerification.RealClosedFieldQE

variable {A : Type*}

/-- Evaluate the existing integer-term syntax in the represented ring. -/
noncomputable def evalTerm [Ring A] (v : ℕ → A) : Term → A
  | .var j => v j
  | .const z => z
  | .add p q => evalTerm v p + evalTerm v q
  | .mul p q => evalTerm v p * evalTerm v q
  | .neg p => -evalTerm v p

theorem evalTerm_map [Ring A] (e : A →+* ℝ) (v : ℕ → A) (p : Term) :
    e (evalTerm v p) = p.eval (e ∘ v) := by
  induction p with
  | var j => rfl
  | const z => simp [evalTerm, Term.eval]
  | add p q hp hq => simp [evalTerm, Term.eval, hp, hq]
  | mul p q hp hq => simp [evalTerm, Term.eval, hp, hq]
  | neg p hp => simp [evalTerm, Term.eval, hp]

/-- A data-returning exact evaluator. `none` means that a quantifier remains in the syntax. -/
noncomputable def evalFormula [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) : Formula → Option Bool
  | .lt p q => some (decide (evalTerm v p < evalTerm v q))
  | .eq p q => some (decide (evalTerm v p = evalTerm v q))
  | .fals => some false
  | .imp p q => do
      let a ← evalFormula v p
      let b ← evalFormula v q
      pure (!a || b)
  | .all _ => none

theorem evalFormula_isSome_iff [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) (p : Formula) : (evalFormula v p).isSome = true ↔ p.IsQF := by
  induction p with
  | lt p q => simp [evalFormula, Formula.IsQF]
  | eq p q => simp [evalFormula, Formula.IsQF]
  | fals => simp [evalFormula, Formula.IsQF]
  | imp p q hp hq =>
      simp only [evalFormula, Formula.IsQF]
      cases he : evalFormula v p <;> cases hf : evalFormula v q <;> simp_all [Formula.IsQF]
  | all p _ => simp [evalFormula, Formula.IsQF]

theorem evalFormula_correct [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (v : ℕ → A) (p : Formula) (hp : p.IsQF) :
    evalFormula v p = some true ↔ p.Holds (e ∘ v) := by
  induction p with
  | lt p q =>
      simpa [evalFormula, Formula.Holds, ← evalTerm_map e v] using
        (he.lt_iff_lt (a := evalTerm v p) (b := evalTerm v q)).symm
  | eq p q =>
      simp [evalFormula, Formula.Holds, ← evalTerm_map e v, he.injective.eq_iff]
  | fals => simp [evalFormula, Formula.Holds]
  | imp p q ihp ihq =>
      have ha := (evalFormula_isSome_iff v p).mpr hp.1
      have hb := (evalFormula_isSome_iff v q).mpr hp.2
      specialize ihp hp.1
      specialize ihq hp.2
      cases hx : evalFormula v p with
      | none => simp [hx] at ha
      | some a =>
        cases hy : evalFormula v q with
        | none => simp [hy] at hb
        | some b =>
          cases a <;> cases b <;>
            simp_all [evalFormula, Formula.Holds]
  | all _ _ => exact hp.elim

/-- Rational coefficients instantiate the evaluator with ordinary executable exact arithmetic. -/
theorem rational_evaluation_correct (v : ℕ → ℚ) (p : Formula) (hp : p.IsQF) :
    evalFormula v p = some true ↔ p.Holds (fun j => (v j : ℝ)) := by
  exact evalFormula_correct (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ)) v p hp

end RealAlgebraicEffective
