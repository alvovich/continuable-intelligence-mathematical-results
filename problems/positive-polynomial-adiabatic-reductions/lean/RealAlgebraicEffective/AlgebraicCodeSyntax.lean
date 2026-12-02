import RealAlgebraicEffective.RootDescriptorSyntax
import RealAlgebraicEffective.CompiledElimination

/-! # Capture-safe represented substitution for exact coefficient formulas

The executable recursion is the existing term/formula fold. Bound zero is retained and
substituted free terms are shifted when passing a quantifier.
-/

namespace RealAlgebraicEffective.AlgebraicCodeSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax RootEncoding

abbrev Substitution := ℕ → TermData

def substituteTerm (σ : Substitution) (t : TermData) : TermData :=
  termFold σ .const (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg) t

theorem substituteTerm_eval (σ : Substitution) (t : TermData) (env : ℕ → ℝ) :
    (substituteTerm σ t).raw.eval env = t.raw.eval (fun i => (σ i).raw.eval env) := by
  rw [substituteTerm, termFold_eq_rec]
  induction t.raw with
  | var i => rfl
  | const z => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

def lift (σ : Substitution) : Substitution
  | 0 => .var 0
  | n + 1 => renameTerm Nat.succ (σ n)

theorem lift_eval (σ : Substitution) (env : ℕ → ℝ) (x : ℝ) :
    (fun i => (lift σ i).raw.eval (cons x env)) = cons x (fun i => (σ i).raw.eval env) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact renameTerm_eval Nat.succ (σ i) (cons x env)

private def subLt (a b : TermData) : Substitution → FormulaData :=
  fun σ => .lt (substituteTerm σ a) (substituteTerm σ b)
private def subEq (a b : TermData) : Substitution → FormulaData :=
  fun σ => .eq (substituteTerm σ a) (substituteTerm σ b)
private def subImp (a b : Substitution → FormulaData) : Substitution → FormulaData :=
  fun σ => .imp (a σ) (b σ)
private def subAll (a : Substitution → FormulaData) : Substitution → FormulaData :=
  fun σ => .all (a (lift σ))

def substitute (σ : Substitution) (f : FormulaData) : FormulaData :=
  formulaDataFold subLt subEq (fun _ => .fals) subImp subAll f σ

private theorem fuel_holds (f : Formula) (n : ℕ) (hn : formulaDepth f ≤ n)
    (σ : Substitution) (env : ℕ → ℝ) :
    (formulaDataFuel subLt subEq (fun _ => .fals) subImp subAll n f σ).raw.Holds env ↔
      f.Holds (fun i => (σ i).raw.eval env) := by
  induction f generalizing n σ env with
  | lt a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change (substituteTerm σ (rebuildTermFuel n a)).raw.eval env <
        (substituteTerm σ (rebuildTermFuel n b)).raw.eval env ↔ _
      rw [substituteTerm_eval, substituteTerm_eval, rebuildTermFuel_raw n a ha,
        rebuildTermFuel_raw n b hb]
      rfl
  | eq a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change (substituteTerm σ (rebuildTermFuel n a)).raw.eval env =
        (substituteTerm σ (rebuildTermFuel n b)).raw.eval env ↔ _
      rw [substituteTerm_eval, substituteTerm_eval, rebuildTermFuel_raw n a ha,
        rebuildTermFuel_raw n b hb]
      rfl
  | fals => cases n <;> rfl
  | imp a b ha hb =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hnb : formulaDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      exact imp_congr (ha n hna σ env) (hb n hnb σ env)
  | all a ha =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change (∀ x, (formulaDataFuel subLt subEq (fun _ => .fals) subImp subAll n a
        (lift σ)).raw.Holds (cons x env)) ↔ _
      simp only [ha n hna, lift_eval]
      rfl

theorem substitute_holds (σ : Substitution) (f : FormulaData) (env : ℕ → ℝ) :
    (substitute σ f).raw.Holds env ↔ f.raw.Holds (fun i => (σ i).raw.eval env) :=
  fuel_holds f.raw f.height f.valid.le σ env

/-- Interpret one free coordinate and set every other free slot to exact zero. -/
def atTerm (f : FormulaData) (t : TermData) : FormulaData :=
  substitute (fun i => match i with | 0 => t | _ + 1 => .const 0) f

theorem atTerm_holds (f : FormulaData) (t : TermData) (env : ℕ → ℝ) :
    (atTerm f t).raw.Holds env ↔ f.raw.Holds (cons (t.raw.eval env) (fun _ => 0)) := by
  rw [atTerm, substitute_holds]
  have he : (fun i => (match i with | 0 => t | _ + 1 => TermData.const 0).raw.eval env) =
      cons (t.raw.eval env) (fun _ => 0) := by
    funext i
    cases i <;> simp [TermData.const, Term.eval, cons]
  rw [he]

def existsFormula (f : FormulaData) : FormulaData := .imp (.all (.imp f .fals)) .fals

theorem existsFormula_holds (f : FormulaData) (env : ℕ → ℝ) :
    (existsFormula f).raw.Holds env ↔ ∃ x, f.raw.Holds (cons x env) := by
  change (¬ ∀ x, ¬ f.raw.Holds (cons x env)) ↔ _
  simp only [not_forall, not_not]

end RealAlgebraicEffective.AlgebraicCodeSyntax
