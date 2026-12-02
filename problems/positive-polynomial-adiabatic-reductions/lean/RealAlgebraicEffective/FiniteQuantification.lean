import RealAlgebraicEffective.AlgebraicCode

/-! Finite simultaneous Boolean assignments represented in the existing real QE syntax.
Closing quantifiers bind coordinates, not assignments. No truth table is constructed. -/
namespace RealAlgebraicEffective.FiniteQuantification

open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax

noncomputable def prefixEnv {n : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else env (i - n)

theorem prefixEnv_zero (x : Fin 0 → ℝ) (env : ℕ → ℝ) : prefixEnv x env = env := by
  funext i
  simp [prefixEnv]

theorem prefixEnv_cons {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (env : ℕ → ℝ) :
    prefixEnv (Fin.cons a x) env = cons a (prefixEnv x env) := by
  funext i
  cases i with
  | zero => simp [prefixEnv, cons]
  | succ i =>
    by_cases h : i < n
    · simp only [prefixEnv, cons, Nat.succ_lt_succ_iff, dif_pos h]
      exact @Fin.cons_succ n (fun _ => ℝ) a x ⟨i, h⟩
    · simp [prefixEnv, cons, h]

/-- Constructor-only existential closure of the first n slots. -/
def close : ℕ → FormulaData → FormulaData :=
  Nat.rec id (fun _ previous f => previous (existsFormula f))

theorem close_holds (n : ℕ) (f : FormulaData) (env : ℕ → ℝ) :
    (close n f).raw.Holds env ↔ ∃ x : Fin n → ℝ, f.raw.Holds (prefixEnv x env) := by
  induction n generalizing f with
  | zero =>
    rw [Fin.exists_fin_zero_pi, prefixEnv_zero]
    rfl
  | succ n ih =>
    change (close n (existsFormula f)).raw.Holds env ↔ _
    rw [ih, Fin.exists_fin_succ_pi]
    simp only [existsFormula_holds, prefixEnv_cons]
    exact exists_comm

abbrev conjoin := allFormulasData

theorem conjoin_holds (fs : List FormulaData) (env : ℕ → ℝ) :
    (conjoin fs).raw.Holds env ↔ ∀ f ∈ fs, f.raw.Holds env := by
  rw [allFormulasData_raw, ExecutableQE.allFormulas_holds]
  simp

end RealAlgebraicEffective.FiniteQuantification
