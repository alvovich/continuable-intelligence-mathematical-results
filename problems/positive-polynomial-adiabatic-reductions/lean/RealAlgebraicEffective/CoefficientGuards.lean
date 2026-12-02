import RealAlgebraicEffective.GuardedData

/-! # Actual parameter formulas for the inherited leading-coefficient branches -/

namespace RealAlgebraicEffective.ExecutableQuery
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial
open ExecutableSupport

/-- Substitute zero for the distinguished variable and restore the free-parameter indices. -/
noncomputable def atZero : Term → Term
  | .var 0 => .const 0
  | .var (i + 1) => .var i
  | .const z => .const z
  | .add a b => .add (atZero a) (atZero b)
  | .mul a b => .mul (atZero a) (atZero b)
  | .neg a => .neg (atZero a)

theorem atZero_correct (t : Term) (env : Env) :
    (atZero t).eval env = t.eval (cons 0 env) := by
  induction t with
  | var i => cases i <;> simp [atZero, Term.eval, cons]
  | const z => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

noncomputable def leadingValue (p : Term) : Term := atZero (leadingTerm p)

theorem leadingValue_eval (p : Term) (env : Env) :
    (leadingValue p).eval env = coeffEval env (termPoly p).leadingCoeff := by
  rw [leadingValue, atZero_correct, ← eval_termPoly, leadingTerm_correct]
  simp only [specialize, map_C, eval_C]

noncomputable def zeroGuard (p : Term) : Formula := .eq (leadingValue p) (.const 0)
noncomputable def negativeGuard (p : Term) : Formula := .lt (leadingValue p) (.const 0)

theorem zeroGuard_isQF (p : Term) : (zeroGuard p).IsQF := trivial
theorem negativeGuard_isQF (p : Term) : (negativeGuard p).IsQF := trivial

theorem zeroGuard_holds (p : Term) (env : Env) :
    (zeroGuard p).Holds env ↔ coeffEval env (termPoly p).leadingCoeff = 0 := by
  change (leadingValue p).eval env = (0 : ℤ) ↔ _
  rw [leadingValue_eval]
  simp

theorem negativeGuard_holds (p : Term) (env : Env) :
    (negativeGuard p).Holds env ↔ coeffEval env (termPoly p).leadingCoeff < 0 := by
  change (leadingValue p).eval env < (0 : ℤ) ↔ _
  rw [leadingValue_eval]
  simp

/-- The three exact signs of the leading coefficient, with original formulas as guards. -/
noncomputable def signTree (p : Term) : Guarded ℚ :=
  .branch (negativeGuard p) (negativeGuard_isQF p) (fun _ => .leaf (-1))
    (fun _ => .branch (zeroGuard p) (zeroGuard_isQF p)
      (fun _ => .leaf 0) (fun _ => .leaf 1))

theorem signTree_correct (p : Term) (env : Env) :
    (signTree p).meaning env = (SignType.sign (coeffEval env (termPoly p).leadingCoeff) : ℚ) := by
  classical
  simp only [signTree, Guarded.meaning, negativeGuard_holds, zeroGuard_holds]
  rcases lt_trichotomy (coeffEval env (termPoly p).leadingCoeff) 0 with h | h | h
  · simp [h, sign_neg h]
  · simp [h]
  · simp [h.ne', h.not_gt, sign_pos h]

/-- Termination fact reused from the same erasure branch of `finiteQF_cauchyIndex`. -/
theorem eraseLeadingTerm_degree_lt (p : Term) (hp : 0 < termDegree p) :
    termDegree (eraseLeadingTerm p) < termDegree p := by
  rw [termDegree_eq] at hp ⊢
  rw [termDegree_eq, eraseLeadingTerm_correct]
  by_cases hz : (termPoly p).eraseLead = 0
  · simpa [hz] using hp
  · exact (natDegree_lt_natDegree_iff hz).mpr
      ((termPoly p).degree_eraseLead_lt (ne_zero_of_natDegree_gt hp))

end RealAlgebraicEffective.ExecutableQuery
