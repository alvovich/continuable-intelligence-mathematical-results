import RealAlgebraicEffective.DeferredFormulaData

/-! # Deferred data with proof-only semantic correspondence

The common fold is unchanged. Its old tree is mentioned only in the Prop `Represents`, rather
than as a data index that Lean's exported generic ABI may retain. No producer accepts that tree.
-/

namespace RealAlgebraicEffective
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax
universe u

/-- Executable deferred fold, with no original-tree parameter in its computational type. -/
structure GuardCode (A : Type u) where
  fold : {B : Type u} → (A → B) →
    ((g : FormulaData) → g.raw.IsQF → (Unit → B) → (Unit → B) → B) → B

namespace GuardCode
variable {A B C : Type u}

/-- Exact old semantics is a separate proposition, erased from all data-producing operations. -/
structure Represents (d : GuardCode A) (q : Guarded A) : Prop where
  correct : ∀ {B : Type u} (l : A → B) (b),
    d.fold l (fun g => b g.raw) = guardedFold l b q

theorem Represents.congr {d : GuardCode A} {q r : Guarded A}
    (h : d.Represents q) (he : q = r) : d.Represents r := he ▸ h

/-- Logical adapter to the previously proved interface; never called by a producer. -/
noncomputable def asDeferred {d : GuardCode A} {q : Guarded A} (h : d.Represents q) :
    DeferredGuarded q := ⟨d.fold, h.correct⟩

def leaf (a : A) : GuardCode A := ⟨fun l _ => l a⟩

def branch (g : FormulaData) (h : g.raw.IsQF) (yes no : Unit → GuardCode A) : GuardCode A :=
  ⟨fun l b => b g h (fun i => (yes i).fold l b) (fun i => (no i).fold l b)⟩

def map (f : A → B) (d : GuardCode A) : GuardCode B := ⟨fun l b => d.fold (l ∘ f) b⟩

def map₂ (f : A → B → C) (d : GuardCode A) (e : GuardCode B) : GuardCode C :=
  ⟨fun l b => d.fold (fun x => e.fold (fun y => l (f x y)) b) b⟩

theorem leaf_represents (a : A) : (leaf a).Represents (.leaf a) := ⟨fun _ _ => rfl⟩

theorem branch_represents (g : FormulaData) (h : g.raw.IsQF)
    (yes no : Unit → GuardCode A) (y n : Unit → Guarded A)
    (hy : ∀ i, (yes i).Represents (y i)) (hn : ∀ i, (no i).Represents (n i)) :
    (branch g h yes no).Represents (.branch g.raw h y n) :=
  ⟨(DeferredGuarded.branch g h (fun i => asDeferred (hy i))
    (fun i => asDeferred (hn i))).correct⟩

theorem map_represents (f : A → B) {d : GuardCode A} {q : Guarded A}
    (h : d.Represents q) : (d.map f).Represents (q.map f) :=
  ⟨(asDeferred h |>.map f).correct⟩

theorem map₂_represents (f : A → B → C) {d : GuardCode A} {e : GuardCode B}
    {q : Guarded A} {r : Guarded B} (hd : d.Represents q) (he : e.Represents r) :
    (map₂ f d e).Represents (Guarded.map₂ f q r) :=
  ⟨(DeferredGuarded.map₂ f (asDeferred hd) (asDeferred he)).correct⟩

/-- Representation is complete for every old guarded tree, without a raw-tree runtime converter. -/
theorem exists_represents (q : Guarded A) : ∃ d : GuardCode A, d.Represents q := by
  obtain ⟨d⟩ := DeferredGuarded.nonempty q
  exact ⟨⟨d.fold⟩, ⟨d.correct⟩⟩

def values (d : GuardCode A) : List A :=
  d.fold (fun a => [a]) (fun _ _ y n => y () ++ n ())

def evalExact {R : Type*} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (env : ℕ → R) (d : GuardCode A) : Option A :=
  d.fold some (fun g _ y n => match evalFormulaData env g with
    | none => none
    | some true => y ()
    | some false => n ())

def fiberData [DecidableEq A] (a : A) (d : GuardCode A) : FormulaData :=
  (d.fold (B := ULift.{u} FormulaData)
    (fun b => ⟨if b = a then FormulaData.imp FormulaData.fals FormulaData.fals
      else FormulaData.fals⟩)
    (fun g _ y n => ⟨conjunctionData (FormulaData.imp g (y ()).down)
      (FormulaData.imp (FormulaData.imp g FormulaData.fals) (n ()).down)⟩)).down

def guardedFormulaData (d : GuardCode FormulaData) : FormulaData :=
  d.fold id (fun g _ y n => conjunctionData (FormulaData.imp g (y ()))
    (FormulaData.imp (FormulaData.imp g FormulaData.fals) (n ())))

theorem values_eq {d : GuardCode A} {q : Guarded A} (h : d.Represents q) :
    d.values = q.values := DeferredGuarded.values_eq (asDeferred h)

theorem fiberData_raw [DecidableEq A] (a : A) {d : GuardCode A} {q : Guarded A}
    (h : d.Represents q) : (d.fiberData a).raw = q.fiber a :=
  DeferredGuarded.fiberData_raw a (asDeferred h)

theorem guardedFormulaData_raw {d : GuardCode FormulaData} {q : Guarded FormulaData}
    (h : d.Represents q) :
    d.guardedFormulaData.raw = ExecutableQE.guardedFormula (q.map FormulaData.raw) :=
  DeferredGuarded.guardedFormulaData_raw (asDeferred h)

theorem evalExact_correct {R : Type*} [Ring R] [LinearOrder R]
    (e : R →+* ℝ) (he : StrictMono e) (env : ℕ → R) {d : GuardCode A} {q : Guarded A}
    (h : d.Represents q) : d.evalExact env = some (q.meaning (e ∘ env)) :=
  DeferredGuarded.evalExact_correct e he env (asDeferred h)

end GuardCode
end RealAlgebraicEffective
