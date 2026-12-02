import RealAlgebraicEffective.GuardedData
import RealAlgebraicEffective.CompiledSyntax

/-! # Executable deferred folds indexed by the original guarded data

The original tree is a logical index, erased from executable code. Each constructor stores
its fold as data; branch children remain thunks. No tree height is measured and no custom
recursive function is compiled. The refinement theorem uses the original structural recursor.
-/

namespace RealAlgebraicEffective
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax
universe u

/-- Logical fold of the original finite tree, with deferred recursive arguments. -/
noncomputable def guardedFold {A B : Type u} (leaf : A → B)
    (branch : (g : Formula) → g.IsQF → (Unit → B) → (Unit → B) → B) : Guarded A → B :=
  Guarded.rec leaf (fun g h _ _ y n => branch g h y n)

/-- A compiled fold whose exact original tree remains in its type. -/
structure DeferredGuarded {A : Type u} (q : Guarded A) where
  fold : {B : Type u} → (A → B) →
    ((g : FormulaData) → g.raw.IsQF → (Unit → B) → (Unit → B) → B) → B
  correct : ∀ {B : Type u} (leaf : A → B) (branch),
    fold leaf (fun g => branch g.raw) = guardedFold leaf branch q

namespace DeferredGuarded
variable {A B C : Type u}

/-- Logical original-syntax algebra for a represented-guard algebra. -/
noncomputable def modelBranch {D : Type u}
    (b : (g : FormulaData) → g.raw.IsQF → (Unit → D) → (Unit → D) → D)
    (g : Formula) (h : g.IsQF) (y n : Unit → D) : D :=
  b (FormulaData.ofRaw g) (by simpa using h) y n

theorem modelBranch_data {D : Type u}
    (b : (g : FormulaData) → g.raw.IsQF → (Unit → D) → (Unit → D) → D)
    (g : FormulaData) (h : g.raw.IsQF) (y n : Unit → D) :
    modelBranch b g.raw h y n = b g h y n := by
  unfold modelBranch
  simp only [FormulaData.ofRaw_rawData]

/-- Exact metadata makes the stored fold valid for every represented-guard algebra. -/
theorem fold_exact {D : Type u} {q : Guarded A} (d : DeferredGuarded q)
    (l : A → D) (b : (g : FormulaData) → g.raw.IsQF → (Unit → D) → (Unit → D) → D) :
    d.fold l b = guardedFold l (modelBranch b) q := by
  have he : (fun g : FormulaData => modelBranch b g.raw) = b := by
    funext g h y n
    exact modelBranch_data b g h y n
  simpa only [he] using d.correct l (modelBranch b)

/-- A leaf performs its supplied leaf operation. -/
def leaf (a : A) : DeferredGuarded (.leaf a) where
  fold l _ := l a
  correct _ _ := rfl

/-- Each child fold is invoked only through the corresponding retained thunk. -/
def branch (g : FormulaData) (h : g.raw.IsQF) {y n : Unit → Guarded A}
    (yes : (i : Unit) → DeferredGuarded (y i))
    (no : (i : Unit) → DeferredGuarded (n i)) : DeferredGuarded (.branch g.raw h y n) where
  fold l b := b g h (fun i => (yes i).fold l b) (fun i => (no i).fold l b)
  correct l b := by
    change b g.raw h _ _ = b g.raw h (fun i => guardedFold l b (y i))
      (fun i => guardedFold l b (n i))
    exact congrArg₂ (b g.raw h) (funext fun i => (yes i).correct l b)
      (funext fun i => (no i).correct l b)

/-- Every original finite guarded object has this representation, with the same thunks. -/
theorem nonempty (q : Guarded A) : Nonempty (DeferredGuarded q) := by
  induction q with
  | leaf a => exact ⟨leaf a⟩
  | branch g h y n hy hn =>
    obtain ⟨gd, hgd⟩ := FormulaData.exists_raw g
    obtain ⟨cy⟩ := hy ()
    obtain ⟨cn⟩ := hn ()
    subst g
    exact ⟨branch gd h (fun i => by cases i; exact cy) (fun i => by cases i; exact cn)⟩

/-- The original map commutes with the exact structural fold. -/
theorem guardedFold_map (f : A → B) (q : Guarded A) (l : B → C) (b) :
    guardedFold l b (q.map f) = guardedFold (l ∘ f) b q := by
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    change b g h _ _ = b g h _ _
    exact congrArg₂ (b g h) (funext hy) (funext hn)

/-- Map is composition of stored folds, without traversing either deferred branch. -/
def map (f : A → B) {q : Guarded A} (a : DeferredGuarded q) : DeferredGuarded (q.map f) where
  fold l b := a.fold (l ∘ f) b
  correct l b := (a.correct (l ∘ f) b).trans (guardedFold_map f q l b).symm

/-- The original two-input map has the same nested-fold representation. -/
theorem guardedFold_map₂ (f : A → B → C) (q : Guarded A) (r : Guarded B)
    {D : Type u} (l : C → D) (b) :
    guardedFold l b (Guarded.map₂ f q r) =
      guardedFold (fun a => guardedFold (fun x => l (f a x)) b r) b q := by
  induction q with
  | leaf a => exact guardedFold_map (f a) r l b
  | branch g h y n hy hn =>
    change b g h _ _ = b g h _ _
    exact congrArg₂ (b g h) (funext hy) (funext hn)

/-- Two-input map composes existing folds and retains all branch thunks. -/
def map₂ (f : A → B → C) {q : Guarded A} {r : Guarded B}
    (a : DeferredGuarded q) (d : DeferredGuarded r) : DeferredGuarded (Guarded.map₂ f q r) where
  fold l b := a.fold (fun x => d.fold (fun y => l (f x y)) b) b
  correct l b := by
    rw [a.correct]
    have he : (fun x => d.fold (fun y => l (f x y)) (fun g => b g.raw)) =
        (fun x => guardedFold (fun y => l (f x y)) b r) :=
      funext fun x => d.correct (fun y => l (f x y)) b
    rw [he]
    exact (guardedFold_map₂ f q r l b).symm

end DeferredGuarded
end RealAlgebraicEffective
