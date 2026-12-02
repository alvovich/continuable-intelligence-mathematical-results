import RealAlgebraicEffective.CompiledQueries

/-! # Structural composition of the original sign-constrained queries

The three query moments are the existing exact interpolation identity, with the same weights.
They remain algebraic expressions, not sampled signs or searched candidates.
-/

namespace RealAlgebraicEffective.CompiledQueries
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledPolynomial CompiledTermOperations Submission.Helpers

abbrev Conditions := List (TermData × SignType)

def rawConditions (cs : Conditions) : ExecutableQuery.Conditions :=
  cs.map (fun c => (c.1.raw, c.2))

/-- The existing list recursion, compiled by the standard List recursor. -/
def constrainedTree (p : TermData) : Conditions → TermData → GuardCode ℚ :=
  List.rec (fun q => rootTree p q) (fun c _ rec q =>
    GuardCode.map₂
      (fun v w => weight₀ c.2 * v + weight₁ c.2 * w.1 + weight₂ c.2 * w.2)
      (rec q) (GuardCode.map₂ Prod.mk (rec (.mul q c.1))
        (rec (.mul q (powerData c.1 2)))))

theorem constrainedTree_represents (p : TermData) (cs : Conditions) (q : TermData) :
    (constrainedTree p cs q).Represents
      (ExecutableQuery.constrainedTree p.raw (rawConditions cs) q.raw) := by
  induction cs generalizing q with
  | nil => exact rootTree_represents p q
  | cons c cs ih =>
    have h := GuardCode.map₂_represents
      (fun v w => weight₀ c.2 * v + weight₁ c.2 * w.1 + weight₂ c.2 * w.2)
      (ih q) (GuardCode.map₂_represents Prod.mk (ih (.mul q c.1))
        (ih (.mul q (powerData c.1 2))))
    exact h.congr (by simp only [rawConditions, List.map_cons, ExecutableQuery.constrainedTree,
      TermData.mul, powerData_raw])

/-- Materialize exactly the old sign-feasible root formula, retaining executable metadata. -/
def rootMeetsFormula (p : TermData) (cs : Conditions) : FormulaData :=
  ((constrainedTree p cs (.const 1)).map (fun r => decide (0 < r))).fiberData true

theorem rootMeetsFormula_raw (p : TermData) (cs : Conditions) :
    (rootMeetsFormula p cs).raw = ExecutableQuery.rootMeetsFormula p.raw (rawConditions cs) := by
  rw [rootMeetsFormula, GuardCode.fiberData_raw true
    (GuardCode.map_represents _ (constrainedTree_represents p cs (.const 1)))]
  rfl

theorem rootMeetsFormula_isQF (p : TermData) (cs : Conditions) :
    (rootMeetsFormula p cs).raw.IsQF := by
  rw [rootMeetsFormula_raw]
  exact ExecutableQuery.rootMeetsFormula_isQF _ _

end RealAlgebraicEffective.CompiledQueries
