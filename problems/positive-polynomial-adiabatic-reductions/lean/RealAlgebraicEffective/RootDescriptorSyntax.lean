import RealAlgebraicEffective.CompiledProjection

/-! # Capture-safe syntax for a uniquely defining critical-root descriptor

The only recursion is the accepted represented term fold and the list recursor.
The second bound variable is inserted between the tested coordinate and its coefficients.
-/

namespace RealAlgebraicEffective.RootEncoding
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax CompiledQueries Submission.Helpers

/-- Rename represented term variables, preserving the original integer coefficients. -/
def renameTerm (ρ : ℕ → ℕ) (t : TermData) : TermData :=
  termFold (fun i => .var (ρ i)) .const (fun _ _ => .add)
    (fun _ _ => .mul) (fun _ => .neg) t

theorem renameTerm_eval (ρ : ℕ → ℕ) (t : TermData) (env : ℕ → ℝ) :
    (renameTerm ρ t).raw.eval env = t.raw.eval (env ∘ ρ) := by
  rw [renameTerm, termFold_eq_rec]
  generalize t.raw = r
  induction r with
  | var i => rfl
  | const z => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

/-- Under ∀y, keep y at zero and move the old coefficient slots past x at one. -/
def insertCandidate : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 2

theorem insertCandidate_env (env : ℕ → ℝ) (x y : ℝ) :
    cons y (cons x env) ∘ insertCandidate = cons y env := by
  funext i
  cases i <;> rfl

/-- An original prescribed sign is syntax, not a computed sign supplied by a caller. -/
def signFormula (p : TermData) : SignType → FormulaData
  | .neg => .lt p (.const 0)
  | .zero => .eq p (.const 0)
  | .pos => .lt (.const 0) p

theorem signFormula_holds (p : TermData) (s : SignType) (env : ℕ → ℝ) :
    (signFormula p s).raw.Holds env ↔ SignType.sign (p.raw.eval env) = s := by
  cases s <;> simp [signFormula, FormulaData.lt, FormulaData.eq, TermData.const,
    Formula.Holds, Term.eval, sign_eq_neg_one_iff, sign_eq_zero_iff, sign_eq_one_iff]

/-- Reuse the existing conjunction constructor; rename only atomic terms. -/
def conditionsFormula (ρ : ℕ → ℕ) : Conditions → FormulaData :=
  List.rec (.imp .fals .fals) (fun c _ rest =>
    conjunctionData (signFormula (renameTerm ρ c.1) c.2) rest)

theorem conditionsFormula_holds (ρ : ℕ → ℕ) (cs : Conditions) (env : ℕ → ℝ) :
    (conditionsFormula ρ cs).raw.Holds env ↔
      ∀ c ∈ cs, SignType.sign (c.1.raw.eval (env ∘ ρ)) = c.2 := by
  induction cs with
  | nil => simp [conditionsFormula, FormulaData.imp, FormulaData.fals, Formula.Holds]
  | cons c cs ih =>
    change (ExecutableQE.conjunction _ _).Holds env ↔ _
    rw [ExecutableQE.conjunction_holds, signFormula_holds, renameTerm_eval]
    change _ ∧ (conditionsFormula ρ cs).raw.Holds env ↔ _
    rw [ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- The original same-carrier conjunction semantics used by projection. -/
def Meets (cs : Conditions) (env : ℕ → ℝ) (x : ℝ) : Prop :=
  meets (ExecutableQuery.conditionsMeaning (rawConditions cs)) env x

theorem meets_iff (cs : Conditions) (env : ℕ → ℝ) (x : ℝ) :
    Meets cs env x ↔ ∀ c ∈ cs, SignType.sign (c.1.raw.eval (cons x env)) = c.2 := by
  simp only [Meets, meets, ExecutableQuery.conditionsMeaning, rawConditions,
    List.map_map, Function.comp_def, List.forall_mem_map, eval_termPoly]

def admissibleFormula (ρ : ℕ → ℕ) (cs : Conditions) (H : TermData) : FormulaData :=
  conjunctionData (conditionsFormula ρ cs) (.eq (renameTerm ρ H) (.const 0))

theorem admissibleFormula_holds (ρ : ℕ → ℕ) (cs : Conditions) (H : TermData)
    (env : ℕ → ℝ) :
    (admissibleFormula ρ cs H).raw.Holds env ↔
      (∀ c ∈ cs, SignType.sign (c.1.raw.eval (env ∘ ρ)) = c.2) ∧
      H.raw.eval (env ∘ ρ) = 0 := by
  change (ExecutableQE.conjunction _ _).Holds env ↔ _
  rw [ExecutableQE.conjunction_holds, conditionsFormula_holds]
  change _ ∧ (renameTerm ρ H).raw.eval env = (0 : ℤ) ↔ _
  rw [renameTerm_eval, Int.cast_zero]

/-- The minimum ranges over admissible critical roots, not over the original open set. -/
def leastFormula (cs : Conditions) (H : TermData) : FormulaData :=
  conjunctionData (admissibleFormula id cs H)
    (.all (.imp (admissibleFormula insertCandidate cs H)
      (.imp (.lt (.var 0) (.var 1)) .fals)))

theorem leastFormula_holds (cs : Conditions) (H : TermData) (env : ℕ → ℝ) (x : ℝ) :
    (leastFormula cs H).raw.Holds (cons x env) ↔
      (Meets cs env x ∧ H.raw.eval (cons x env) = 0) ∧
      ∀ y, (Meets cs env y ∧ H.raw.eval (cons y env) = 0) → x ≤ y := by
  change (ExecutableQE.conjunction _ _).Holds (cons x env) ↔ _
  rw [ExecutableQE.conjunction_holds, admissibleFormula_holds]
  simp only [Function.comp_id, ← meets_iff]
  change _ ∧ (∀ y, (admissibleFormula insertCandidate cs H).raw.Holds
    (cons y (cons x env)) → ¬ y < x) ↔ _
  simp only [admissibleFormula_holds, insertCandidate_env, ← meets_iff, not_lt]

end RealAlgebraicEffective.RootEncoding
