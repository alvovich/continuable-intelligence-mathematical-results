import RealAlgebraicEffective.CompiledProjection
import RealAlgebraicEffective.CompiledFormulaFold
import RealAlgebraicEffective.QuantifierData

/-! # Exact transport of the existing data-returning quantifier elimination

Only the structural folds and output carriers change. Clause formation, projection and all
quantifier equations remain those of ExecutableQE, for every free real parameter.
-/

namespace RealAlgebraicEffective.CompiledElimination
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledQueries CompiledProjection

abbrev Clauses := List Conditions

def rawClauses (cs : Clauses) : ExecutableQE.Clauses := cs.map rawConditions

def combineClauses (as bs : Clauses) : Clauses := as.flatMap (fun a => bs.map (a ++ ·))

theorem rawClauses_combine (as bs : Clauses) :
    rawClauses (combineClauses as bs) =
      ExecutableQE.combineClauses (rawClauses as) (rawClauses bs) := by
  simp [rawClauses, combineClauses, ExecutableQE.combineClauses, rawConditions,
    List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

def difference (a b : TermData) : TermData := .add a (.neg b)

def clauseLt (a b : TermData) : Bool → Clauses :=
  fun t => if t then [[(difference a b, -1)]]
    else [[(difference a b, 0)], [(difference a b, 1)]]

def clauseEq (a b : TermData) : Bool → Clauses :=
  fun t => if t then [[(difference a b, 0)]]
    else [[(difference a b, -1)], [(difference a b, 1)]]

def clauseFalse : Bool → Clauses := fun t => if t then [] else [[]]

def clauseImp (a b : Bool → Clauses) : Bool → Clauses :=
  fun t => if t then a false ++ b true else combineClauses (a true) (b false)

def clauses (f : FormulaData) : Bool → Clauses :=
  formulaDataFold clauseLt clauseEq clauseFalse clauseImp (fun _ _ => []) f

theorem clauses_raw (f : FormulaData) (b : Bool) :
    rawClauses (clauses f b) = ExecutableQE.clauses f.raw b := by
  let dec := fun c : Bool → Clauses => fun b => rawClauses (c b)
  let rim := fun a b : Bool → ExecutableQE.Clauses =>
    fun t : Bool => if t then a false ++ b true
      else ExecutableQE.combineClauses (a true) (b false)
  have h := formulaDataFold_fusion dec clauseLt clauseEq clauseFalse clauseImp
    (fun _ _ => []) (fun a b => ExecutableQE.clauses (.lt a b))
    (fun a b => ExecutableQE.clauses (.eq a b)) (ExecutableQE.clauses .fals)
    rim (fun _ _ => [])
    (by intro a b; funext t; cases t <;> rfl)
    (by intro a b; funext t; cases t <;> rfl)
    (by funext t; cases t <;> rfl)
    (by
      intro a b; funext t; cases t
      · exact rawClauses_combine _ _
      · exact List.map_append)
    (by intro a; rfl) f
  have hr : Formula.rec (fun a b => ExecutableQE.clauses (.lt a b))
      (fun a b => ExecutableQE.clauses (.eq a b)) (ExecutableQE.clauses .fals)
      (fun _ _ => rim) (fun _ _ _ => []) f.raw = ExecutableQE.clauses f.raw := by
    induction f.raw with
    | lt a b => rfl
    | eq a b => rfl
    | fals => rfl
    | imp a b ha hb =>
      exact (congrArg₂ rim ha hb).trans (by funext t; cases t <;> rfl)
    | all a ha => rfl
  exact congrFun (h.trans hr) b

def notFormula (f : FormulaData) : FormulaData := .imp f .fals

def disjunction (a b : FormulaData) : FormulaData := .imp (notFormula a) b

def anyFormulas (fs : List FormulaData) : FormulaData := fs.foldr disjunction .fals

theorem anyFormulas_raw (fs : List FormulaData) :
    (anyFormulas fs).raw = ExecutableQE.anyFormulas (fs.map FormulaData.raw) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact congrArg (ExecutableQE.disjunction f.raw) ih

def project (f : FormulaData) : FormulaData := anyFormulas ((clauses f true).map projectConditions)

theorem project_raw (f : FormulaData) : (project f).raw = ExecutableQE.project f.raw := by
  rw [project, anyFormulas_raw]
  simp only [List.map_map, Function.comp_def, projectConditions_raw]
  have hc := congrArg
    (fun cs => ExecutableQE.anyFormulas (cs.map ExecutableQE.projectConditions))
    (clauses_raw f true)
  simpa only [rawClauses, List.map_map, Function.comp_def, ExecutableQE.project] using hc

/-- Complete executable elimination, retaining exact metadata on the returned QF formula. -/
def eliminate (f : FormulaData) : FormulaData :=
  formulaDataFold .lt .eq .fals .imp (fun a => notFormula (project (notFormula a))) f

theorem eliminate_raw (f : FormulaData) :
    (eliminate f).raw = ExecutableQE.eliminate f.raw := by
  have h := formulaDataFold_fusion FormulaData.raw FormulaData.lt FormulaData.eq FormulaData.fals
    FormulaData.imp (fun a => notFormula (project (notFormula a)))
    Formula.lt Formula.eq Formula.fals
    Formula.imp (fun a => (ExecutableQE.project a.not).not)
    (by intros; rfl) (by intros; rfl) rfl (by intros; rfl)
    (by
      intro a
      change (project (notFormula a)).raw.not = _
      rw [project_raw]
      rfl) f
  refine h.trans ?_
  induction f.raw with
  | lt a b => rfl
  | eq a b => rfl
  | fals => rfl
  | imp a b ha hb => exact congrArg₂ Formula.imp ha hb
  | all a ha => exact congrArg (fun q => (ExecutableQE.project q.not).not) ha

theorem eliminate_isQF (f : FormulaData) : (eliminate f).raw.IsQF := by
  rw [eliminate_raw]
  exact ExecutableQE.eliminate_isQF _

theorem eliminate_holds (f : FormulaData) (env : ℕ → ℝ) :
    (eliminate f).raw.Holds env ↔ f.raw.Holds env := by
  rw [eliminate_raw]
  exact ExecutableQE.eliminate_holds _ _

end RealAlgebraicEffective.CompiledElimination
