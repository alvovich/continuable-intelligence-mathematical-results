import RealAlgebraicEffective.CompiledSignConditions
import RealAlgebraicEffective.QEClauses

/-! # Existing existential projection on represented finite sign conditions

The active family uses the same symbolic zero guards and the same polynomial sampling theorem.
Represented leaves retain metadata; their raw image is exactly the old finite guarded family.
-/

namespace RealAlgebraicEffective.CompiledProjection
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledPolynomial CompiledTermOperations CompiledQueries

/-- Exact composition of the existing guarded maps. -/
theorem map_map {A B C : Type*} (f : A → B) (g : B → C) (q : Guarded A) :
    (q.map f).map g = q.map (g ∘ f) := by
  induction q with
  | leaf a => rfl
  | branch x h y n hy hn =>
    change Guarded.branch x h _ _ = Guarded.branch x h _ _
    exact congrArg₂ (Guarded.branch x h) (funext hy) (funext hn)

def coefficientValue (p : TermData) (i : ℕ) : TermData :=
  atZero (coefficientTerm i (normalize p))

theorem coefficientValue_raw (p : TermData) (i : ℕ) :
    (coefficientValue p i).raw = ExecutableQE.coefficientValue p.raw i := by
  rw [coefficientValue, atZero_raw, coefficientTerm_raw, normalize_eq]; rfl

def specializesZero (p : TermData) : FormulaData :=
  allFormulasData ((List.range (termDegree p + 1)).map
    (fun i => .eq (coefficientValue p i) (.const 0)))

theorem specializesZero_raw (p : TermData) :
    (specializesZero p).raw = ExecutableQE.specializesZero p.raw := by
  rw [specializesZero, allFormulasData_raw, termDegree_eq]
  simp only [List.map_map, Function.comp_def, FormulaData.eq, TermData.const, coefficientValue_raw]
  rfl

theorem specializesZero_isQF (p : TermData) : (specializesZero p).raw.IsQF := by
  rw [specializesZero_raw]
  exact ExecutableQE.specializesZero_isQF _

def rawTerms (ps : List TermData) : List Term := ps.map TermData.raw

/-- Logical represented-leaf model only; the executable owner is the unindexed fold below. -/
noncomputable def familyModel : List TermData → Guarded (List TermData) :=
  List.rec (.leaf []) (fun p _ r => .branch (specializesZero p).raw
    (specializesZero_isQF p) (fun _ => r) (fun _ => r.map (p :: ·)))

theorem familyModel_raw (ps : List TermData) :
    (familyModel ps).map rawTerms = ExecutableQE.activeFamily (rawTerms ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Guarded.branch (specializesZero p).raw _
      (fun _ => (familyModel ps).map rawTerms)
      (fun _ => ((familyModel ps).map (p :: ·)).map rawTerms) = _
    simp only [specializesZero_raw]
    change Guarded.branch _ _ _ _ = Guarded.branch _ _ _ _
    apply congrArg₂ (Guarded.branch (ExecutableQE.specializesZero p.raw) _)
    · exact funext fun _ => ih
    · funext u
      change ((familyModel ps).map (p :: ·)).map rawTerms =
        (ExecutableQE.activeFamily (rawTerms ps)).map (p.raw :: ·)
      rw [map_map, ← ih, map_map]
      rfl

/-- Existing active-family construction, keeping guards and their children deferred. -/
def activeFamily : List TermData → GuardCode (List TermData) :=
  List.rec (GuardCode.leaf []) (fun p _ rec =>
    GuardCode.branch (specializesZero p) (specializesZero_isQF p)
      (fun _ => rec) (fun _ => rec.map (p :: ·)))

theorem activeFamily_represents (ps : List TermData) :
    (activeFamily ps).Represents (familyModel ps) := by
  induction ps with
  | nil => exact GuardCode.leaf_represents []
  | cons p ps ih =>
    exact GuardCode.branch_represents (specializesZero p) (specializesZero_isQF p)
      _ _ _ _ (fun _ => ih) (fun _ => GuardCode.map_represents (p :: ·) ih)

def productTerm (ps : List TermData) : TermData := ps.foldr TermData.mul (.const 1)

theorem productTerm_raw (ps : List TermData) :
    (productTerm ps).raw = ExecutableQE.productTerm (rawTerms ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (Term.mul p.raw) ih

def sampleTerm (p : TermData) : TermData :=
  .mul p (.add (.mul (.add (powerData (.var 0) 2) (.const 1)) (derivativeTerm p))
    (.neg (.mul (.const (termDegree p + 1)) (.mul (.var 0) p))))

theorem sampleTerm_raw (p : TermData) : (sampleTerm p).raw = ExecutableQE.sampleTerm p.raw := by
  change Term.mul p.raw (Term.add (Term.mul (Term.add (powerData (.var 0) 2).raw (.const 1))
    (derivativeTerm p).raw) (Term.neg (Term.mul (.const (termDegree p + 1))
      (Term.mul (.var 0) p.raw)))) = _
  rw [derivativeTerm_raw, powerData_raw, termDegree_eq]
  rfl

/-- Same exact finite-root projection for arbitrary sign conjunctions. -/
def projectConditionsGeneral (cs : Conditions) : FormulaData :=
  ((activeFamily (cs.map Prod.fst)).map
    (fun ps => rootMeetsFormula (sampleTerm (productTerm ps)) cs)).guardedFormulaData

theorem projectConditionsGeneral_raw (cs : Conditions) :
    (projectConditionsGeneral cs).raw =
      ExecutableQE.projectConditionsGeneral (rawConditions cs) := by
  rw [projectConditionsGeneral, GuardCode.guardedFormulaData_raw
    (GuardCode.map_represents _ (activeFamily_represents (cs.map Prod.fst))), map_map]
  have hf : (FormulaData.raw ∘ (fun ps => rootMeetsFormula (sampleTerm (productTerm ps)) cs)) =
      ((fun ps => ExecutableQuery.rootMeetsFormula
        (ExecutableQE.sampleTerm (ExecutableQE.productTerm ps)) (rawConditions cs)) ∘
          rawTerms) := by
    funext ps
    simp only [Function.comp_apply, rootMeetsFormula_raw, sampleTerm_raw, productTerm_raw]
  rw [hf, ← map_map, familyModel_raw]
  simp only [ExecutableQE.projectConditionsGeneral, rawTerms, rawConditions,
    List.map_map, Function.comp_def]

/-- Preserve the equality-first branch and its original zero-specialization alternative. -/
def projectConditions (cs : Conditions) : FormulaData :=
  (List.rec (motive := fun _ : Conditions => Unit → FormulaData)
    (fun _ => FormulaData.imp .fals .fals) (fun c rest rec _ =>
    match c.2 with
    | .zero => conjunctionData
        (.imp (specializesZero c.1) (rec ()))
        (.imp (.imp (specializesZero c.1) .fals) (rootMeetsFormula c.1 rest))
    | .neg | .pos => projectConditionsGeneral (c :: rest)) cs) ()

/-- Exact equality to the original eager fold, including represented output metadata.
Only the unused recursive argument in a nonzero-sign branch is no longer evaluated. -/
theorem projectConditions_eq_eager (cs : Conditions) :
    projectConditions cs =
      List.rec (FormulaData.imp .fals .fals) (fun c rest rec =>
        match c.2 with
        | .zero => conjunctionData
            (.imp (specializesZero c.1) rec)
            (.imp (.imp (specializesZero c.1) .fals) (rootMeetsFormula c.1 rest))
        | .neg | .pos => projectConditionsGeneral (c :: rest)) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨term, sign⟩ := c
    cases sign with
    | neg => rfl
    | pos => rfl
    | zero =>
      change conjunctionData (.imp (specializesZero term) (projectConditions cs)) _ = _
      rw [ih]

theorem projectConditions_raw (cs : Conditions) :
    (projectConditions cs).raw = ExecutableQE.projectConditions (rawConditions cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p, s⟩ := c
    cases s with
    | neg => exact projectConditionsGeneral_raw _
    | pos => exact projectConditionsGeneral_raw _
    | zero =>
      change ExecutableQE.conjunction (.imp (specializesZero p).raw (projectConditions cs).raw)
        (.imp (Formula.imp (specializesZero p).raw .fals) (rootMeetsFormula p cs).raw) = _
      rw [specializesZero_raw, rootMeetsFormula_raw, ih]
      rfl

end RealAlgebraicEffective.CompiledProjection
