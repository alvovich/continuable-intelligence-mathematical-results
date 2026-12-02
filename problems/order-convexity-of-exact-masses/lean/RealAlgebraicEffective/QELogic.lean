import RealAlgebraicEffective.ConstrainedQueryData

/-! # Finite Boolean composition in the original formula syntax -/

namespace RealAlgebraicEffective.ExecutableQE
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open ExecutableQuery ExecutableSupport

abbrev conjunction := Submission.LeanEval.ProgramVerification.RealClosedFieldQE.Formula.and
abbrev disjunction := Submission.LeanEval.ProgramVerification.RealClosedFieldQE.Formula.or
abbrev truth : Formula := .not .fals

theorem conjunction_holds (a b : Formula) (env : Env) :
    (conjunction a b).Holds env ↔ a.Holds env ∧ b.Holds env := by
  simp only [conjunction, Submission.LeanEval.ProgramVerification.RealClosedFieldQE.Formula.and,
    Formula.not, Formula.Holds]
  tauto

theorem disjunction_holds (a b : Formula) (env : Env) :
    (disjunction a b).Holds env ↔ a.Holds env ∨ b.Holds env := by
  simp only [disjunction, Submission.LeanEval.ProgramVerification.RealClosedFieldQE.Formula.or,
    Formula.not, Formula.Holds]
  tauto

noncomputable def allFormulas : List Formula → Formula
  | [] => truth
  | a :: as => conjunction a (allFormulas as)

noncomputable def anyFormulas : List Formula → Formula
  | [] => .fals
  | a :: as => disjunction a (anyFormulas as)

theorem allFormulas_isQF (fs : List Formula) (h : ∀ f ∈ fs, f.IsQF) :
    (allFormulas fs).IsQF := by
  induction fs with
  | nil => exact ⟨trivial, trivial⟩
  | cons f fs ih =>
    exact ⟨⟨h f (by simp), ⟨ih (fun q hq => h q (by simp [hq])), trivial⟩⟩, trivial⟩

theorem anyFormulas_isQF (fs : List Formula) (h : ∀ f ∈ fs, f.IsQF) :
    (anyFormulas fs).IsQF := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨⟨h f (by simp), trivial⟩,
      ih (fun q hq => h q (by simp [hq]))⟩

theorem allFormulas_holds (fs : List Formula) (env : Env) :
    (allFormulas fs).Holds env ↔ ∀ f ∈ fs, f.Holds env := by
  induction fs with
  | nil => simp [allFormulas, truth, Formula.not, Formula.Holds]
  | cons f fs ih => simp only [allFormulas, conjunction_holds, ih, List.mem_cons, forall_eq_or_imp]

theorem anyFormulas_holds (fs : List Formula) (env : Env) :
    (anyFormulas fs).Holds env ↔ ∃ f ∈ fs, f.Holds env := by
  induction fs with
  | nil => simp [anyFormulas, Formula.Holds]
  | cons f fs ih => simp only [anyFormulas, disjunction_holds, ih, List.mem_cons,
      exists_eq_or_imp]

/-- Flatten a finite guarded formula without choosing parameter values. -/
noncomputable def guardedFormula : Guarded Formula → Formula
  | .leaf f => f
  | .branch g _ y n => conjunction (.imp g (guardedFormula (y ())))
      (.imp g.not (guardedFormula (n ())))

theorem guardedFormula_isQF (q : Guarded Formula) (h : ∀ f ∈ q.values, f.IsQF) :
    (guardedFormula q).IsQF := by
  induction q with
  | leaf f => exact h f (by simp [Guarded.values])
  | branch g hg y n hy hn =>
    have hy := hy () (fun f hf => h f (List.mem_append_left _ hf))
    have hn := hn () (fun f hf => h f (List.mem_append_right _ hf))
    exact ⟨⟨⟨hg, hy⟩, ⟨⟨⟨hg, trivial⟩, hn⟩, trivial⟩⟩, trivial⟩

theorem guardedFormula_holds (q : Guarded Formula) (env : Env) :
    (guardedFormula q).Holds env ↔ (q.meaning env).Holds env := by
  classical
  induction q with
  | leaf f => rfl
  | branch g hg y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    change (conjunction _ _).Holds env ↔ _
    rw [conjunction_holds]
    change ((g.Holds env → (guardedFormula (y ())).Holds env) ∧
      (¬ g.Holds env → (guardedFormula (n ())).Holds env)) ↔ _
    rw [hy, hn]
    by_cases h : g.Holds env <;> simp [Guarded.meaning, h]

end RealAlgebraicEffective.ExecutableQE
