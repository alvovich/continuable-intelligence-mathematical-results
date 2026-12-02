import RealAlgebraicEffective.DeferredGuarded
import RealAlgebraicEffective.CompiledEvaluation
import RealAlgebraicEffective.QELogic

/-! # Exact old guarded operations through their stored compiled folds -/

namespace RealAlgebraicEffective.DeferredGuarded
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax
universe u
variable {A : Type u}

/-- Materialization uses the existing finite branches; no assignments are sampled. -/
def values {q : Guarded A} (d : DeferredGuarded q) : List A :=
  d.fold List.singleton (fun _ _ y n => y () ++ n ())

theorem values_eq {q : Guarded A} (d : DeferredGuarded q) : d.values = q.values := by
  rw [values, d.correct List.singleton (fun _ _ y n => y () ++ n ())]
  clear d
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn => exact congrArg₂ List.append (hy ()) (hn ())

/-- Compute the same fiber formula through the nonrecursive fold interface. -/
def fiber [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q) : Formula :=
  (d.fold (B := ULift.{u} Formula) (fun b => ⟨if b = a then .not .fals else .fals⟩)
    (fun g _ y n => ⟨ExecutableQE.conjunction (.imp g.raw (y ()).down)
      (.imp g.raw.not (n ()).down)⟩)).down

theorem fiber_eq [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q) :
    d.fiber a = q.fiber a := by
  rw [fiber, d.correct (fun b => (⟨if b = a then .not .fals else .fals⟩ : ULift.{u} Formula))
    (fun g _ y n => ⟨ExecutableQE.conjunction (.imp g (y ()).down)
      (.imp g.not (n ()).down)⟩)]
  clear d
  induction q with
  | leaf b => rfl
  | branch g h y n hy hn =>
    exact congrArg₂ (fun a b => ExecutableQE.conjunction (.imp g a) (.imp g.not b))
      (hy ()) (hn ())

/-- Only the selected branch thunk is called after exact guard evaluation. -/
def evalExact {B : Type*} [Ring B] [LT B] [DecidableLT B] [DecidableEq B]
    (env : ℕ → B) {q : Guarded A} (d : DeferredGuarded q) : Option A :=
  d.fold some (fun g _ y n =>
    match evalFormulaData env g with
    | none => none
    | some true => y ()
    | some false => n ())

theorem evalExact_eq {B : Type*} [Ring B] [LT B] [DecidableLT B] [DecidableEq B]
    (env : ℕ → B) {q : Guarded A} (d : DeferredGuarded q) :
    d.evalExact env = q.evalExact env := by
  unfold evalExact
  simp_rw [evalFormulaData_eq]
  rw [d.correct some (fun g _ y n => match evalFormula env g with
    | none => none
    | some true => y ()
    | some false => n ())]
  clear d
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    change (match evalFormula env g with
      | none => none
      | some true => _
      | some false => _) = _
    cases he : evalFormula env g with
    | none => simp [Guarded.evalExact, he]
    | some b =>
      cases b
      · simp only [Guarded.evalExact, he]
        exact hn ()
      · simp only [Guarded.evalExact, he]
        exact hy ()

/-- Real correctness is inherited from the same old tree, not assumed by the encoding. -/
theorem evalExact_correct {B : Type*} [Ring B] [LinearOrder B]
    (e : B →+* ℝ) (he : StrictMono e) (env : ℕ → B)
    {q : Guarded A} (d : DeferredGuarded q) :
    d.evalExact env = some (q.meaning (e ∘ env)) := by
  rw [evalExact_eq]
  exact Guarded.evalExact_correct e he env q

/-- The old QF fiber guarantee is transported through literal formula equality. -/
theorem fiber_isQF [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q) :
    (d.fiber a).IsQF := by
  rw [fiber_eq]
  exact q.fiber_isQF a

/-- Exact parameter-fiber semantics is inherited for every real environment. -/
theorem fiber_holds [DecidableEq A] (a : A) {q : Guarded A} (d : DeferredGuarded q)
    (env : ℕ → ℝ) : (d.fiber a).Holds env ↔ q.meaning env = a := by
  rw [fiber_eq]
  exact q.fiber_holds a env

/-- Materialize the exact old guarded formula, without a recursive compiled implementation. -/
def guardedFormula {q : Guarded Formula} (d : DeferredGuarded q) : Formula :=
  d.fold id (fun g _ y n => ExecutableQE.conjunction (.imp g.raw (y ()))
    (.imp g.raw.not (n ())))

theorem guardedFormula_eq {q : Guarded Formula} (d : DeferredGuarded q) :
    d.guardedFormula = ExecutableQE.guardedFormula q := by
  rw [guardedFormula, d.correct id (fun g _ y n => ExecutableQE.conjunction
    (.imp g (y ())) (.imp g.not (n ())))]
  clear d
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    exact congrArg₂ (fun a b => ExecutableQE.conjunction (.imp g a) (.imp g.not b))
      (hy ()) (hn ())

end RealAlgebraicEffective.DeferredGuarded
