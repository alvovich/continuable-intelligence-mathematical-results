import RealAlgebraicEffective.DeferredOperations
import RealAlgebraicEffective.StandardRefinements

/-! # Guarded outputs retain executable syntax metadata

Formula materialization must preserve the construction-derived heights, so the next consumer
can evaluate or transform the result without compiling the old syntax recursor.
-/

namespace RealAlgebraicEffective.DeferredGuarded
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax
universe u
variable {A : Type u}

/-- The same fiber formula, with exact metadata computed by its constructors. -/
def fiberData [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q) : FormulaData :=
  (d.fold (B := ULift.{u} FormulaData)
    (fun b => ⟨if b = a then FormulaData.imp FormulaData.fals FormulaData.fals
      else FormulaData.fals⟩)
    (fun g _ y n => ⟨conjunctionData (FormulaData.imp g (y ()).down)
      (FormulaData.imp (FormulaData.imp g FormulaData.fals) (n ()).down)⟩)).down

theorem fiberData_raw [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q) :
    (d.fiberData a).raw = q.fiber a := by
  rw [fiberData, d.fold_exact]
  clear d
  induction q with
  | leaf b =>
    by_cases h : b = a <;>
      simp [guardedFold, Guarded.fiber, h, FormulaData.imp, FormulaData.fals, Formula.not]
  | branch g h y n hy hn =>
    change ExecutableQE.conjunction (.imp (FormulaData.ofRaw g).raw _)
      (.imp (FormulaData.ofRaw g).raw.not _) = _
    rw [FormulaData.ofRaw_raw]
    exact congrArg₂ (fun a b => ExecutableQE.conjunction (.imp g a) (.imp g.not b))
      (hy ()) (hn ())

/-- Guarded formula output computes its own height while preserving all original clauses. -/
def guardedFormulaData {q : Guarded FormulaData} (d : DeferredGuarded q) : FormulaData :=
  d.fold id (fun g _ y n => conjunctionData (FormulaData.imp g (y ()))
    (FormulaData.imp (FormulaData.imp g FormulaData.fals) (n ())))

theorem guardedFormulaData_raw {q : Guarded FormulaData} (d : DeferredGuarded q) :
    d.guardedFormulaData.raw = ExecutableQE.guardedFormula (q.map FormulaData.raw) := by
  rw [guardedFormulaData, d.fold_exact]
  clear d
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    change ExecutableQE.conjunction (.imp (FormulaData.ofRaw g).raw _)
      (.imp (FormulaData.ofRaw g).raw.not _) = _
    rw [FormulaData.ofRaw_raw]
    exact congrArg₂ (fun a b => ExecutableQE.conjunction (.imp g a) (.imp g.not b))
      (hy ()) (hn ())

/-- On a true guard only its selected child determines execution. -/
theorem evalExact_branch_true {B : Type*} [Ring B] [LT B] [DecidableLT B] [DecidableEq B]
    (env : ℕ → B) (g : FormulaData) (h : g.raw.IsQF)
    {y n : Unit → Guarded A} (yes : (i : Unit) → DeferredGuarded (y i))
    (no : (i : Unit) → DeferredGuarded (n i))
    (hg : evalFormulaData env g = some true) :
    (branch g h yes no).evalExact env = (yes ()).evalExact env := by
  simp only [evalExact, branch, hg]

/-- On a false guard execution ignores the unselected child thunk. -/
theorem evalExact_branch_false {B : Type*} [Ring B] [LT B] [DecidableLT B] [DecidableEq B]
    (env : ℕ → B) (g : FormulaData) (h : g.raw.IsQF)
    {y n : Unit → Guarded A} (yes : (i : Unit) → DeferredGuarded (y i))
    (no : (i : Unit) → DeferredGuarded (n i))
    (hg : evalFormulaData env g = some false) :
    (branch g h yes no).evalExact env = (no ()).evalExact env := by
  simp only [evalExact, branch, hg]

end RealAlgebraicEffective.DeferredGuarded
