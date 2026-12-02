import RealAlgebraicEffective.RemainderSpecialization

/-! # Finite guarded data for the existing quantifier-free language

Every branch carries an actual quantifier-free formula. Its two finite child trees are
deferred behind Unit so evaluation does not eagerly expand unused products. Constructors never
evaluate real parameters. Structural projections return the finite value list and the formula
of each fiber.
-/

namespace RealAlgebraicEffective
open LeanEval.ProgramVerification.RealClosedFieldQE

inductive Guarded (A : Type*) where
  | leaf : A → Guarded A
  | branch : (g : Formula) → g.IsQF → (Unit → Guarded A) → (Unit → Guarded A) → Guarded A

namespace Guarded
variable {A B C : Type*}

noncomputable def meaning (env : ℕ → ℝ) : Guarded A → A := by
  classical
  exact Guarded.rec (fun a => a) (fun g _ _ _ y n => if g.Holds env then y () else n ())

noncomputable def map (f : A → B) : Guarded A → Guarded B
  | .leaf a => .leaf (f a)
  | .branch g h y n => .branch g h (fun _ => map f (y ())) (fun _ => map f (n ()))

noncomputable def map₂ (f : A → B → C) : Guarded A → Guarded B → Guarded C
  | .leaf a, q => map (f a) q
  | .branch g h y n, q => .branch g h (fun _ => map₂ f (y ()) q) (fun _ => map₂ f (n ()) q)

theorem meaning_map (f : A → B) (q : Guarded A) (env : ℕ → ℝ) :
    (q.map f).meaning env = f (q.meaning env) := by
  classical
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change (if g.Holds env then ((y ()).map f).meaning env else ((n ()).map f).meaning env) = _
    rw [hy, hn]
    by_cases hg : g.Holds env <;> simp [meaning, hg]

theorem meaning_map₂ (f : A → B → C) (q : Guarded A) (r : Guarded B) (env : ℕ → ℝ) :
    (map₂ f q r).meaning env = f (q.meaning env) (r.meaning env) := by
  classical
  induction q with
  | leaf a => exact meaning_map (f a) r env
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change (if g.Holds env then (map₂ f (y ()) r).meaning env
      else (map₂ f (n ()) r).meaning env) = _
    rw [hy, hn]
    by_cases hg : g.Holds env <;> simp [meaning, hg]

noncomputable def values : Guarded A → List A
  | .leaf a => [a]
  | .branch _ _ y n => values (y ()) ++ values (n ())

theorem meaning_mem_values (q : Guarded A) (env : ℕ → ℝ) :
    q.meaning env ∈ q.values := by
  classical
  induction q with
  | leaf a => exact List.mem_singleton_self _
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change (if g.Holds env then (y ()).meaning env else (n ()).meaning env) ∈
      (y ()).values ++ (n ()).values
    by_cases hg : g.Holds env
    · rw [if_pos hg]; exact List.mem_append_left _ hy
    · rw [if_neg hg]; exact List.mem_append_right _ hn

/-- The exact fiber formula, with no enumeration of possible parameter assignments. -/
noncomputable def fiber [DecidableEq A] (a : A) : Guarded A → Formula
  | .leaf b => if b = a then .not .fals else .fals
  | .branch g _ y n =>
    Submission.LeanEval.ProgramVerification.RealClosedFieldQE.Formula.and
      (.imp g (fiber a (y ()))) (.imp g.not (fiber a (n ())))

theorem fiber_isQF [DecidableEq A] (a : A) (q : Guarded A) : (q.fiber a).IsQF := by
  induction q with
  | leaf b => by_cases h : b = a <;> simp [fiber, h, Formula.not, Formula.IsQF]
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change ((g.IsQF ∧ ((y ()).fiber a).IsQF) ∧
      (((g.IsQF ∧ True) ∧ ((n ()).fiber a).IsQF) ∧ True)) ∧ True
    exact ⟨⟨⟨h, hy⟩, ⟨⟨⟨h, trivial⟩, hn⟩, trivial⟩⟩, trivial⟩

theorem fiber_holds [DecidableEq A] (a : A) (q : Guarded A) (env : ℕ → ℝ) :
    (q.fiber a).Holds env ↔ q.meaning env = a := by
  classical
  induction q with
  | leaf b => by_cases h : b = a <;> simp [fiber, h, Formula.not, Formula.Holds, meaning]
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change (¬((g.Holds env → ((y ()).fiber a).Holds env) →
      ¬(¬g.Holds env → ((n ()).fiber a).Holds env))) ↔ _
    rw [hy, hn]
    by_cases hg : g.Holds env <;> simp [meaning, hg]

/-- The concrete guarded representation realizes the old semantic finite-QF-map predicate. -/
theorem finiteQFMap (q : Guarded A) :
    Submission.Helpers.FiniteQFMap (q.meaning) := by
  classical
  refine ⟨q.values.toFinset, fun env => List.mem_toFinset.mpr (meaning_mem_values q env), ?_⟩
  intro a
  exact ⟨q.fiber a, fiber_isQF a q, fun env => fiber_holds a q env⟩

/-- Execute the guarded data using the previously declared exact ordered-ring evaluator. -/
noncomputable def evalExact [Ring B] [LT B] [DecidableLT B] [DecidableEq B]
    (env : ℕ → B) : Guarded A → Option A
  | .leaf a => some a
  | .branch g _ y n =>
    match evalFormula env g with
    | none => none
    | some true => evalExact env (y ())
    | some false => evalExact env (n ())

theorem evalExact_correct [Ring B] [LinearOrder B]
    (e : B →+* ℝ) (he : StrictMono e) (env : ℕ → B) (q : Guarded A) :
    q.evalExact env = some (q.meaning (e ∘ env)) := by
  induction q with
  | leaf a => rfl
  | branch g h y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    have hs := (evalFormula_isSome_iff env g).mpr h
    have ht := evalFormula_correct e he env g h
    cases hb : evalFormula env g with
    | none => simp [hb] at hs
    | some b =>
      cases b <;> simp_all [evalExact, meaning]

end Guarded
end RealAlgebraicEffective
