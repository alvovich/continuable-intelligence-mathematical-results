import RealAlgebraicEffective.QEClauses

/-! # Data-returning quantifier elimination for the original real-field syntax

The recursive producer is ordinary Lean code. Its correctness uses the existing Cauchy-index
and same-sign root theorems through the preceding guarded producers; no existence theorem is
turned into data with `Classical.choose`.
-/

namespace RealAlgebraicEffective.ExecutableQE
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers

/-- Eliminate all quantifiers, leaving every free parameter symbolic. -/
noncomputable def eliminate : Formula → Formula
  | .lt a b => .lt a b
  | .eq a b => .eq a b
  | .fals => .fals
  | .imp a b => .imp (eliminate a) (eliminate b)
  | .all a => (project (eliminate a).not).not

theorem eliminate_isQF (f : Formula) : (eliminate f).IsQF := by
  induction f with
  | lt a b => trivial
  | eq a b => trivial
  | fals => trivial
  | imp a b ha hb => exact ⟨ha, hb⟩
  | all a ha => exact ⟨project_isQF _, trivial⟩

theorem eliminate_holds (f : Formula) (env : Env) :
    (eliminate f).Holds env ↔ f.Holds env := by
  induction f generalizing env with
  | lt a b => rfl
  | eq a b => rfl
  | fals => rfl
  | imp a b ha hb => exact imp_congr (ha env) (hb env)
  | all a ha =>
    change (¬ (project (eliminate a).not).Holds env) ↔ ∀ x, a.Holds (cons x env)
    rw [project_holds (eliminate a).not (show (eliminate a).not.IsQF from
      ⟨eliminate_isQF a, trivial⟩) env]
    change (¬ ∃ x, ¬ (eliminate a).Holds (cons x env)) ↔ _
    simp only [not_exists, not_not, ha]

/-- Exact agreement with the already accepted semantic QE, without copying its choice operation. -/
theorem eliminate_agrees_semantic (f : Formula) (env : Env) :
    (eliminate f).Holds env ↔
      (Submission.LeanEval.ProgramVerification.RealClosedFieldQE.qe f).Holds env :=
  (eliminate_holds f env).trans
    (Submission.LeanEval.ProgramVerification.RealClosedFieldQE.holds_qe f env).symm

/-- Exact evaluation after data-producing elimination over a declared exact coefficient carrier. -/
theorem eliminate_evalExact {A : Type*} [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (env : ℕ → A) (f : Formula) :
    evalFormula env (eliminate f) = some true ↔ f.Holds (e ∘ env) :=
  (evalFormula_correct e he env (eliminate f) (eliminate_isQF f)).trans
    (eliminate_holds f (e ∘ env))

end RealAlgebraicEffective.ExecutableQE
