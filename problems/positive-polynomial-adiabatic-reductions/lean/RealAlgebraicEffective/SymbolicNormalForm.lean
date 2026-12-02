import RealAlgebraicEffective.Representation
import Mathlib.Algebra.Ring.GrindInstances
import Lean.Data.RArray

/-! # Existing Lean polynomial normalization for the existing QE syntax

Only the syntax translation and its interpretation bridge are new. The polynomial data,
normalizer and arbitrary-ring correctness theorem belong to Lean's CommSolver. The resulting
data do not assume a real valuation or decide a symbolic parameter guard.
-/

namespace RealAlgebraicEffective

open LeanEval.ProgramVerification.RealClosedFieldQE
namespace SymbolicNormalForm

/-- Translate the existing integer term, preserving every variable index. -/
noncomputable def ringExpr : Term → Lean.Grind.CommRing.Expr
  | .var i => .var i
  | .const k => .intCast k
  | .add a b => .add (ringExpr a) (ringExpr b)
  | .mul a b => .mul (ringExpr a) (ringExpr b)
  | .neg a => .neg (ringExpr a)

/-- A bound derived from the input syntax, not a cutoff on available variables. -/
noncomputable def arity : Term → ℕ
  | .var i => i + 1
  | .const _ => 0
  | .add a b | .mul a b => max (arity a) (arity b)
  | .neg a => arity a

/-- Actual finite polynomial data from the toolchain's existing normalizer. -/
noncomputable def normalize (t : Term) : Lean.Grind.CommRing.Poly := (ringExpr t).toPoly

theorem ringExpr_denote {A : Type*} [CommRing A] (ctx : Lean.RArray A) (t : Term) :
    (ringExpr t).denote ctx = evalTerm ctx.get t := by
  induction t with
  | var i => rfl
  | const k => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

/-- Normalization reuses the existing kernel theorem for every commutative ring. -/
theorem normalize_denote {A : Type*} [CommRing A] (ctx : Lean.RArray A) (t : Term) :
    (normalize t).denote ctx = evalTerm ctx.get t := by
  rw [normalize, Lean.Grind.CommRing.Expr.denote_toPoly, ringExpr_denote]

/-- The exact symbolic interpretation already used by the accepted QE. -/
noncomputable def parameterVariable (i : ℕ) : Submission.Helpers.ParamPoly :=
  Submission.Helpers.termPoly (.var i)

noncomputable def parameterContext (n : ℕ) : Lean.RArray Submission.Helpers.ParamPoly :=
  .ofFn (fun i : Fin (n + 1) => parameterVariable i) (Nat.succ_pos n)

theorem parameterContext_get (n i : ℕ) (hi : i ≤ n) :
    (parameterContext n).get i = parameterVariable i := by
  exact Lean.RArray.get_ofFn _ _ ⟨i, Nat.lt_succ_of_le hi⟩

theorem evalTerm_parameterContext (t : Term) (n : ℕ) (hn : arity t ≤ n) :
    evalTerm (parameterContext n).get t = Submission.Helpers.termPoly t := by
  induction t with
  | var i =>
    change (parameterContext n).get i = parameterVariable i
    exact parameterContext_get n i (by simpa only [arity] using Nat.le_trans (Nat.le_succ i) hn)
  | const k => simp [evalTerm, Submission.Helpers.termPoly]
  | add a b ha hb =>
    have h := max_le_iff.mp hn
    simp only [evalTerm, Submission.Helpers.termPoly, ha h.1, hb h.2]
  | mul a b ha hb =>
    have h := max_le_iff.mp hn
    simp only [evalTerm, Submission.Helpers.termPoly, ha h.1, hb h.2]
  | neg a ha => simp only [evalTerm, Submission.Helpers.termPoly, ha hn]

/-- The normalized data denote exactly the old parametric polynomial, with no added premise. -/
theorem normalize_termPoly (t : Term) :
    (normalize t).denote (parameterContext (arity t)) = Submission.Helpers.termPoly t := by
  rw [normalize_denote, evalTerm_parameterContext t (arity t) le_rfl]

/-- The same polynomial identity holds under every real free-parameter valuation. -/
theorem normalize_real_evaluation (t : Term) (env : Submission.Helpers.Env) (x : ℝ) :
    (Submission.Helpers.specialize env
      ((normalize t).denote (parameterContext (arity t)))).eval x = t.eval (cons x env) := by
  rw [normalize_termPoly, Submission.Helpers.eval_termPoly]

/-- A returned zero normal form is a positive certificate; no converse is claimed here. -/
theorem termPoly_eq_zero_of_normalize_eq_zero (t : Term) (h : normalize t = .num 0) :
    Submission.Helpers.termPoly t = 0 := by
  rw [← normalize_termPoly t, h]
  simp [Lean.Grind.CommRing.Poly.denote]

/-- Direct consumer of the already implemented exact polynomial-code reifier. -/
noncomputable def normalizeCode {A : Type*} [DecidableEq A] {n : ℕ} (p : PolynomialCode A n) :
    Lean.Grind.CommRing.Poly := normalize (p.term p.coefficients)

theorem normalizeCode_termPoly {A : Type*} [DecidableEq A] {n : ℕ}
    (p : PolynomialCode A n) :
    (normalizeCode p).denote (parameterContext (arity (p.term p.coefficients))) =
      Submission.Helpers.termPoly (p.term p.coefficients) :=
  normalize_termPoly (p.term p.coefficients)

end SymbolicNormalForm
end RealAlgebraicEffective
