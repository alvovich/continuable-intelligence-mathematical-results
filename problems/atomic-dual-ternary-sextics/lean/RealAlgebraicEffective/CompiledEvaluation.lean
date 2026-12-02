import RealAlgebraicEffective.CompiledSyntax
import RealAlgebraicEffective.Evaluation

/-! # Exact evaluation through the compiled structural folds -/

namespace RealAlgebraicEffective.CompiledSyntax
open LeanEval.ProgramVerification.RealClosedFieldQE
variable {A : Type*}

/-- Term evaluation uses the same ring operations and no recursive compiled helper. -/
def evalTermData [Ring A] (v : ℕ → A) (t : TermData) : A :=
  termFold v (fun z => (z : A)) (fun _ _ a b => a + b) (fun _ _ a b => a * b)
    (fun _ a => -a) t

theorem termFuel_eval_eq [Ring A] (v : ℕ → A) (t : Term) {n : ℕ}
    (hn : termDepth t ≤ n) :
    termFuel v (fun z => (z : A)) (fun _ _ a b => a + b) (fun _ _ a b => a * b)
      (fun _ a => -a) n t = evalTerm v t := by
  rw [termFuel_eq_rec _ _ _ _ _ t hn]
  clear hn
  induction t with
  | var i => rfl
  | const z => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

theorem evalTermData_eq [Ring A] (v : ℕ → A) (t : TermData) :
    evalTermData v t = evalTerm v t.raw := termFuel_eval_eq v t.raw t.valid.le

/-- Formula evaluation uses its constructor-derived structural bound, including atomic terms. -/
def formulaEvalFuel [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) : ℕ → Formula → Option Bool :=
  Nat.rec (fun _ => none) (fun n rec f =>
    let term := termFuel v (fun z => (z : A)) (fun _ _ a b => a + b)
      (fun _ _ a b => a * b) (fun _ a => -a) n
    match f with
    | .lt a b => some (decide (term a < term b))
    | .eq a b => some (decide (term a = term b))
    | .fals => some false
    | .imp a b => do
        let x ← rec a
        let y ← rec b
        pure (!x || y)
    | .all _ => none)

theorem formulaEvalFuel_eq [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) (f : Formula) {n : ℕ} (hn : formulaDepth f ≤ n) :
    formulaEvalFuel v n f = evalFormula v f := by
  induction f generalizing n with
  | lt a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn; omega
      simp only [formulaEvalFuel, evalFormula, termFuel_eval_eq v a ha, termFuel_eval_eq v b hb]
  | eq a b =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have ha : termDepth a ≤ n := by simp [formulaDepth] at hn; omega
      have hb : termDepth b ≤ n := by simp [formulaDepth] at hn; omega
      simp only [formulaEvalFuel, evalFormula, termFuel_eval_eq v a ha, termFuel_eval_eq v b hb]
  | fals => cases n <;> simp_all [formulaDepth, formulaEvalFuel, evalFormula]
  | imp a b ha hb =>
    cases n with
    | zero => simp [formulaDepth] at hn
    | succ n =>
      have hna : formulaDepth a ≤ n := by simp [formulaDepth] at hn ⊢; omega
      have hnb : formulaDepth b ≤ n := by simp [formulaDepth] at hn ⊢; omega
      change (do
        let x ← formulaEvalFuel v n a
        let y ← formulaEvalFuel v n b
        pure (!x || y)) = _
      rw [ha hna, hb hnb]
      rfl
  | all a _ => cases n <;> simp_all [formulaDepth, formulaEvalFuel, evalFormula]

/-- Total quantifier-free evaluation on the represented input carrier. -/
def evalFormulaData [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) (f : FormulaData) : Option Bool := formulaEvalFuel v f.height f.raw

theorem evalFormulaData_eq [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) (f : FormulaData) : evalFormulaData v f = evalFormula v f.raw :=
  formulaEvalFuel_eq v f.raw f.valid.le

theorem evalFormulaData_isSome_iff [Ring A] [LT A] [DecidableLT A] [DecidableEq A]
    (v : ℕ → A) (f : FormulaData) : (evalFormulaData v f).isSome = true ↔ f.raw.IsQF := by
  rw [evalFormulaData_eq]
  exact evalFormula_isSome_iff v f.raw

theorem evalFormulaData_correct [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (v : ℕ → A) (f : FormulaData) (hf : f.raw.IsQF) :
    evalFormulaData v f = some true ↔ f.raw.Holds (e ∘ v) := by
  rw [evalFormulaData_eq]
  exact evalFormula_correct e he v f.raw hf

end RealAlgebraicEffective.CompiledSyntax
