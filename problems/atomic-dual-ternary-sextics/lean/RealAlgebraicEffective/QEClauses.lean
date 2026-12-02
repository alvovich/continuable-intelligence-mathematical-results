import RealAlgebraicEffective.QESampling

/-! # Structural Boolean compilation and exact existential projection

The finite clauses are obtained from the input formula constructors. No proof candidates,
parameter assignments or roots are searched by this compiler.
-/

namespace RealAlgebraicEffective.ExecutableQE
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open ExecutableQuery

abbrev Clauses := List Conditions

def combineClauses (as bs : Clauses) : Clauses :=
  as.flatMap (fun a => bs.map (a ++ ·))

def difference (a b : Term) : Term := .add a (.neg b)

/-- Positive and negative structural normal forms in the original three-sign language. -/
noncomputable def clauses : Formula → Bool → Clauses
  | .lt a b, true => [[(difference a b, -1)]]
  | .lt a b, false => [[(difference a b, 0)], [(difference a b, 1)]]
  | .eq a b, true => [[(difference a b, 0)]]
  | .eq a b, false => [[(difference a b, -1)], [(difference a b, 1)]]
  | .fals, true => []
  | .fals, false => [[]]
  | .imp a b, true => clauses a false ++ clauses b true
  | .imp a b, false => combineClauses (clauses a true) (clauses b false)
  | .all _, _ => []

theorem meets_append (a b : Conditions) (env : Env) (x : ℝ) :
    meets (conditionsMeaning (a ++ b)) env x ↔
      meets (conditionsMeaning a) env x ∧ meets (conditionsMeaning b) env x := by
  simp only [conditionsMeaning, List.map_append, meets, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨ha, hb⟩ c (hc | hc)
    · exact ha c hc
    · exact hb c hc

theorem clauses_correct (f : Formula) (hf : f.IsQF) (env : Env) (x : ℝ) (b : Bool) :
    (∃ cs ∈ clauses f b, meets (conditionsMeaning cs) env x) ↔
      if b then f.Holds (cons x env) else ¬ f.Holds (cons x env) := by
  induction f generalizing b with
  | lt a d =>
    have hv : (specialize env (termPoly (difference a d))).eval x =
        a.eval (cons x env) - d.eval (cons x env) := by
      rw [eval_termPoly]
      rfl
    cases b
    · have ho : (a.eval (cons x env) = d.eval (cons x env) ∨
          d.eval (cons x env) < a.eval (cons x env)) ↔
          ¬ a.eval (cons x env) < d.eval (cons x env) := by
        rw [not_lt, le_iff_eq_or_lt]
        exact or_congr eq_comm Iff.rfl
      simpa [clauses, conditionsMeaning, meets, hv, Formula.Holds,
        sign_eq_zero_iff, sign_eq_one_iff, sub_pos, sub_eq_zero] using ho
    · simp [clauses, conditionsMeaning, meets, hv, Formula.Holds,
        sign_eq_neg_one_iff, sub_neg]
  | eq a d =>
    have hv : (specialize env (termPoly (difference a d))).eval x =
        a.eval (cons x env) - d.eval (cons x env) := by
      rw [eval_termPoly]
      rfl
    cases b <;> simp [clauses, conditionsMeaning, meets, hv, Formula.Holds,
      sign_eq_neg_one_iff, sign_eq_zero_iff, sign_eq_one_iff, sub_neg, sub_pos,
      sub_eq_zero]
  | fals => cases b <;> simp [clauses, conditionsMeaning, meets, Formula.Holds]
  | imp a d ha hd =>
    have ha := ha hf.1
    have hd := hd hf.2
    cases b
    · simp only [clauses, combineClauses, List.mem_flatMap, List.mem_map]
      change (∃ cs, (∃ as, as ∈ clauses a true ∧
        ∃ bs, bs ∈ clauses d false ∧ as ++ bs = cs) ∧
        meets (conditionsMeaning cs) env x) ↔ ¬ (a.Holds _ → d.Holds _)
      constructor
      · rintro ⟨_, ⟨as, ha', bs, hb', rfl⟩, hm⟩
        obtain ⟨hma, hmb⟩ := (meets_append as bs env x).mp hm
        exact fun h => (hd false).mp ⟨bs, hb', hmb⟩ (h ((ha true).mp ⟨as, ha', hma⟩))
      · intro h
        have hh : a.Holds (cons x env) ∧ ¬ d.Holds (cons x env) := by tauto
        obtain ⟨as, ha', hma⟩ := (ha true).mpr hh.1
        obtain ⟨bs, hb', hmb⟩ := (hd false).mpr hh.2
        exact ⟨as ++ bs, ⟨as, ha', bs, hb', rfl⟩,
          (meets_append as bs env x).mpr ⟨hma, hmb⟩⟩
    · simp only [clauses, List.mem_append, exists_or, or_and_right]
      rw [ha false, hd true]
      change (¬ a.Holds (cons x env) ∨ d.Holds (cons x env)) ↔ (a.Holds _ → d.Holds _)
      tauto
  | all a ha => exact hf.elim

/-- Finite guarded root queries compile a whole conjunction of signs. -/
noncomputable def projectConditionsGeneral (cs : Conditions) : Formula :=
  guardedFormula ((activeFamily (cs.map Prod.fst)).map
    (fun ps => rootMeetsFormula (sampleTerm (productTerm ps)) cs))

theorem guardedFormula_map_isQF {A : Type*} (f : A → Formula) (q : Guarded A)
    (hf : ∀ a, (f a).IsQF) : (guardedFormula (q.map f)).IsQF := by
  induction q with
  | leaf a => exact hf a
  | branch g hg y n hy hn =>
    have hy := hy ()
    have hn := hn ()
    exact ⟨⟨⟨hg, hy⟩, ⟨⟨⟨hg, trivial⟩, hn⟩, trivial⟩⟩, trivial⟩

theorem projectConditionsGeneral_isQF (cs : Conditions) : (projectConditionsGeneral cs).IsQF :=
  guardedFormula_map_isQF _ _ (fun _ => rootMeetsFormula_isQF _ _)

theorem projectConditionsGeneral_holds (cs : Conditions) (env : Env) :
    (projectConditionsGeneral cs).Holds env ↔ ∃ x, meets (conditionsMeaning cs) env x := by
  rw [projectConditionsGeneral, guardedFormula_holds, Guarded.meaning_map, rootMeetsFormula_holds]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => active_sample_meets cs env x hx⟩

/-- An equality already supplies the sampling roots; preserve its zero-specialization branch. -/
noncomputable def projectConditions : Conditions → Formula
  | [] => truth
  | (p, .zero) :: cs => conjunction
      (.imp (specializesZero p) (projectConditions cs))
      (.imp (specializesZero p).not (rootMeetsFormula p cs))
  | cs => projectConditionsGeneral cs

theorem meets_cons_iff (p : Term) (s : SignType) (cs : Conditions) (env : Env) (x : ℝ) :
    meets (conditionsMeaning ((p, s) :: cs)) env x ↔
      SignType.sign ((specialize env (termPoly p)).eval x) = s ∧
        meets (conditionsMeaning cs) env x := by
  simp only [conditionsMeaning, List.map_cons, meets, List.mem_cons, forall_eq_or_imp]

theorem projectConditions_isQF (cs : Conditions) : (projectConditions cs).IsQF := by
  induction cs with
  | nil => exact ⟨trivial, trivial⟩
  | cons c cs ih =>
    obtain ⟨p, s⟩ := c
    cases s with
    | neg => exact projectConditionsGeneral_isQF _
    | pos => exact projectConditionsGeneral_isQF _
    | zero => exact ⟨⟨⟨specializesZero_isQF p, ih⟩,
        ⟨⟨⟨specializesZero_isQF p, trivial⟩, rootMeetsFormula_isQF p cs⟩, trivial⟩⟩,
        trivial⟩

theorem projectConditions_holds (cs : Conditions) (env : Env) :
    (projectConditions cs).Holds env ↔ ∃ x, meets (conditionsMeaning cs) env x := by
  induction cs with
  | nil => simp [projectConditions, truth, conditionsMeaning, meets, Formula.not, Formula.Holds]
  | cons c cs ih =>
    obtain ⟨p, s⟩ := c
    cases s with
    | neg => exact projectConditionsGeneral_holds _ _
    | pos => exact projectConditionsGeneral_holds _ _
    | zero =>
      change (conjunction _ _).Holds env ↔ _
      rw [conjunction_holds]
      change (((specializesZero p).Holds env → (projectConditions cs).Holds env) ∧
        (¬ (specializesZero p).Holds env → (rootMeetsFormula p cs).Holds env)) ↔ _
      rw [specializesZero_holds, ih, rootMeetsFormula_holds]
      simp only [meets_cons_iff]
      by_cases hz : specialize env (termPoly p) = 0
      · simp [hz]
      · simp only [hz, false_implies, not_false_eq_true, true_implies, true_and]
        apply exists_congr
        intro x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hz]
        change (_ = 0 ∧ _) ↔ ((SignType.sign _ : SignType) = 0 ∧ _)
        rw [sign_eq_zero_iff]

noncomputable def project (f : Formula) : Formula :=
  anyFormulas ((clauses f true).map projectConditions)

theorem project_isQF (f : Formula) : (project f).IsQF := by
  apply anyFormulas_isQF
  intro q hq
  obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hq
  exact projectConditions_isQF cs

theorem project_holds (f : Formula) (hf : f.IsQF) (env : Env) :
    (project f).Holds env ↔ ∃ x, f.Holds (cons x env) := by
  simp only [project, anyFormulas_holds, List.mem_map]
  constructor
  · rintro ⟨_, ⟨cs, hcs, rfl⟩, h⟩
    obtain ⟨x, hx⟩ := (projectConditions_holds cs env).mp h
    exact ⟨x, (clauses_correct f hf env x true).mp ⟨cs, hcs, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨cs, hcs, h⟩ := (clauses_correct f hf env x true).mpr hx
    exact ⟨_, ⟨cs, hcs, rfl⟩, (projectConditions_holds cs env).mpr ⟨x, h⟩⟩

end RealAlgebraicEffective.ExecutableQE
