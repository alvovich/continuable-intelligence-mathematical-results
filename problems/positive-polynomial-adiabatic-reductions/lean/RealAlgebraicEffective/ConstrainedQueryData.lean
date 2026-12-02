import RealAlgebraicEffective.RootQueryData

/-! # Exact sign constraints by the existing three-point interpolation identity

The three branches below are the three algebraic moments in `constrainedQuery_cons`.
They are not sampled signs or a search among candidate proofs.
-/

namespace RealAlgebraicEffective.ExecutableQuery
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open ExecutableSupport

abbrev Conditions := List (Term × SignType)

noncomputable def conditionsMeaning (cs : Conditions) : SignConditions :=
  cs.map (fun c => (termPoly c.1, c.2))

/-- Realize the existing sign-indicator interpolation on actual guarded query data. -/
noncomputable def constrainedTree (p : Term) : Conditions → Term → Guarded ℚ
  | [], q => rootTree p q
  | (a, s) :: cs, q =>
    Guarded.map₂ (fun v w => weight₀ s * v + weight₁ s * w.1 + weight₂ s * w.2)
      (constrainedTree p cs q)
      (Guarded.map₂ Prod.mk (constrainedTree p cs (.mul q a))
        (constrainedTree p cs (.mul q (termPower a 2))))

theorem constrainedTree_correct (p : Term) (cs : Conditions) (q : Term) (env : Env) :
    (constrainedTree p cs q).meaning env =
      constrainedQuery (termPoly p) (conditionsMeaning cs) (termPoly q) env := by
  induction cs generalizing q with
  | nil =>
    simpa only [constrainedTree, conditionsMeaning, List.map_nil, constrainedQuery_nil] using
      rootTree_correct p q env
  | cons c cs ih =>
    obtain ⟨a, s⟩ := c
    simp only [constrainedTree, Guarded.meaning_map₂, ih, conditionsMeaning,
      List.map_cons, constrainedQuery_cons, termPoly, termPower_correct]

noncomputable def constrainedFiber (p : Term) (cs : Conditions) (q : Term) (r : ℚ) : Formula :=
  (constrainedTree p cs q).fiber r

theorem constrainedFiber_isQF (p : Term) (cs : Conditions) (q : Term) (r : ℚ) :
    (constrainedFiber p cs q r).IsQF := Guarded.fiber_isQF _ _

theorem constrainedFiber_holds (p : Term) (cs : Conditions) (q : Term) (r : ℚ) (env : Env) :
    (constrainedFiber p cs q r).Holds env ↔
      constrainedQuery (termPoly p) (conditionsMeaning cs) (termPoly q) env = r := by
  rw [constrainedFiber, Guarded.fiber_holds, constrainedTree_correct]

/-- A concrete QF formula deciding the existence of a root meeting every supplied sign condition. -/
noncomputable def rootMeetsFormula (p : Term) (cs : Conditions) : Formula :=
  ((constrainedTree p cs (.const 1)).map (fun r => decide (0 < r))).fiber true

theorem rootMeetsFormula_isQF (p : Term) (cs : Conditions) : (rootMeetsFormula p cs).IsQF :=
  Guarded.fiber_isQF _ _

theorem rootMeetsFormula_holds (p : Term) (cs : Conditions) (env : Env) :
    (rootMeetsFormula p cs).Holds env ↔
      ∃ x ∈ (specialize env (termPoly p)).roots.toFinset, meets (conditionsMeaning cs) env x := by
  rw [rootMeetsFormula, Guarded.fiber_holds, Guarded.meaning_map, decide_eq_true_eq,
    constrainedTree_correct]
  simpa only [termPoly, map_one] using
    constrainedQuery_one_pos_iff (termPoly p) (conditionsMeaning cs) env

end RealAlgebraicEffective.ExecutableQuery
