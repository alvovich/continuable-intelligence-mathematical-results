import RealAlgebraicEffective.FiniteQuantification
import RealAlgebraicEffective.AlgebraicCoverage
import Mathlib.Analysis.Matrix.Order

/-! # Exact complex matrix positivity in the existing real QE syntax -/

namespace AdiabaticPositivity.QE

open Matrix
open scoped ComplexOrder
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax RootEncoding AlgebraicCodeSyntax
open RealAlgebraicEffective.FiniteQuantification

/-- A polynomial complex term is its two real polynomial coordinates. -/
structure ComplexTerm where
  re : TermData
  im : TermData

namespace ComplexTerm

noncomputable def eval (z : ComplexTerm) (env : ℕ → ℝ) : ℂ := ⟨z.re.raw.eval env, z.im.raw.eval env⟩

def constant (k : ℤ) : ComplexTerm := ⟨.const k, .const 0⟩

def add (a b : ComplexTerm) : ComplexTerm := ⟨.add a.re b.re, .add a.im b.im⟩

def neg (a : ComplexTerm) : ComplexTerm := ⟨.neg a.re, .neg a.im⟩

def mul (a b : ComplexTerm) : ComplexTerm :=
  ⟨.add (.mul a.re b.re) (.neg (.mul a.im b.im)), .add (.mul a.re b.im) (.mul a.im b.re)⟩

def conj (a : ComplexTerm) : ComplexTerm := ⟨a.re, .neg a.im⟩

def rename (f : ℕ → ℕ) (a : ComplexTerm) : ComplexTerm :=
  ⟨renameTerm f a.re, renameTerm f a.im⟩

@[simp]
theorem eval_constant (k : ℤ) (env : ℕ → ℝ) : (constant k).eval env = (k : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [eval, constant, TermData.const, Term.eval]

@[simp]
theorem eval_add (a b : ComplexTerm) (env : ℕ → ℝ) :
    (a.add b).eval env = a.eval env + b.eval env := rfl

@[simp]
theorem eval_neg (a : ComplexTerm) (env : ℕ → ℝ) : (a.neg).eval env = -a.eval env := rfl

@[simp]
theorem eval_mul (a b : ComplexTerm) (env : ℕ → ℝ) :
    (a.mul b).eval env = a.eval env * b.eval env := rfl

@[simp]
theorem eval_conj (a : ComplexTerm) (env : ℕ → ℝ) :
    a.conj.eval env = star (a.eval env) := rfl

@[simp]
theorem eval_rename (f : ℕ → ℕ) (a : ComplexTerm) (env : ℕ → ℝ) :
    (rename f a).eval env = a.eval (env ∘ f) := by
  apply Complex.ext <;> apply renameTerm_eval

def sumList (l : List ComplexTerm) : ComplexTerm := l.foldr add (constant 0)

theorem eval_sumList (l : List ComplexTerm) (env : ℕ → ℝ) :
    (sumList l).eval env = (l.map fun z => z.eval env).sum := by
  induction l with
  | nil => simp [sumList]
  | cons z l ih =>
    change (z.add (sumList l)).eval env = z.eval env + (l.map fun z => z.eval env).sum
    rw [eval_add, ih]

def sum (n : ℕ) (f : Fin n → ComplexTerm) : ComplexTerm := sumList (List.ofFn f)

@[simp]
theorem eval_sum (n : ℕ) (f : Fin n → ComplexTerm) (env : ℕ → ℝ) :
    (sum n f).eval env = ∑ i, (f i).eval env := by
  rw [sum, eval_sumList, List.map_ofFn, List.sum_ofFn]
  rfl

def eqFormula (a b : ComplexTerm) : FormulaData :=
  conjunctionData (.eq a.re b.re) (.eq a.im b.im)

@[simp]
theorem eqFormula_holds (a b : ComplexTerm) (env : ℕ → ℝ) :
    (eqFormula a b).raw.Holds env ↔ a.eval env = b.eval env := by
  rw [eqFormula, AlgebraicCode.conjunction_holds, Complex.ext_iff]
  rfl

def nonnegFormula (a : ComplexTerm) : FormulaData :=
  conjunctionData (.imp (.lt a.re (.const 0)) .fals) (.eq (.const 0) a.im)

@[simp]
theorem nonnegFormula_holds (a : ComplexTerm) (env : ℕ → ℝ) :
    (nonnegFormula a).raw.Holds env ↔ 0 ≤ a.eval env := by
  rw [nonnegFormula, AlgebraicCode.conjunction_holds, Complex.nonneg_iff]
  change (¬ a.re.raw.eval env < (0 : ℤ)) ∧ (0 : ℤ) = a.im.raw.eval env ↔ _
  simp [not_lt, eval]

end ComplexTerm

/-- Universal closure of the first n free slots, with capture-safe body endowment. -/
def closeAll (n : ℕ) (f : FormulaData) : FormulaData := .imp (close n (.imp f .fals)) .fals

theorem closeAll_holds (n : ℕ) (f : FormulaData) (env : ℕ → ℝ) :
    (closeAll n f).raw.Holds env ↔ ∀ x : Fin n → ℝ, f.raw.Holds (prefixEnv x env) := by
  change (¬ (close n (.imp f .fals)).raw.Holds env) ↔ _
  rw [close_holds]
  change (¬ ∃ x : Fin n → ℝ, ¬ f.raw.Holds (prefixEnv x env)) ↔ _
  simp only [not_exists, Classical.not_not]

def allFinite (n : ℕ) (f : Fin n → FormulaData) : FormulaData :=
  allFormulasData (List.ofFn f)

theorem allFinite_holds (n : ℕ) (f : Fin n → FormulaData) (env : ℕ → ℝ) :
    (allFinite n f).raw.Holds env ↔ ∀ i, (f i).raw.Holds env := by
  change (conjoin (List.ofFn f)).raw.Holds env ↔ _
  rw [conjoin_holds]
  simp only [List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

noncomputable def evalMatrix {n : ℕ} (A : Fin n → Fin n → ComplexTerm) (env : ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (A i j).eval env

def hermitianFormula (n : ℕ) (A : Fin n → Fin n → ComplexTerm) : FormulaData :=
  allFinite n fun i => allFinite n fun j =>
    ComplexTerm.eqFormula (A j i).conj (A i j)

theorem hermitianFormula_holds (n : ℕ) (A : Fin n → Fin n → ComplexTerm) (env : ℕ → ℝ) :
    (hermitianFormula n A).raw.Holds env ↔ (evalMatrix A env).IsHermitian := by
  rw [hermitianFormula, allFinite_holds]
  simp only [allFinite_holds, ComplexTerm.eqFormula_holds, ComplexTerm.eval_conj]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h.eq i) j⟩

private def vectorVariable (n : ℕ) (j : Fin n) : ComplexTerm :=
  ⟨.var j, .var (n + (j : ℕ))⟩

def quadraticBody (n : ℕ) (A : Fin n → Fin n → ComplexTerm) : ComplexTerm :=
  ComplexTerm.sum n fun i => (vectorVariable n i).conj.mul (ComplexTerm.sum n fun j =>
    ((A i j).rename (2 * n + ·)).mul (vectorVariable n j))

private def vectorFromPrefix {n : ℕ} (v : Fin (2 * n) → ℝ) (i : Fin n) : ℂ :=
  ⟨v ⟨i, by omega⟩, v ⟨n + (i : ℕ), by omega⟩⟩

private theorem vectorFromPrefix_surjective (n : ℕ) :
    Function.Surjective (@vectorFromPrefix n) := by
  intro z
  let v (i : Fin (2 * n)) : ℝ :=
    if h : i < n then (z ⟨i,h⟩).re else (z ⟨(i : ℕ)-n, by omega⟩).im
  refine ⟨v, ?_⟩
  funext i
  apply Complex.ext
  · change v ⟨i, _⟩ = _
    simp [v, i.isLt]
  · change v ⟨n + (i : ℕ), _⟩ = _
    simp [v, show ¬n + (i : ℕ) < n by omega]

theorem quadraticBody_eval (n : ℕ) (A : Fin n → Fin n → ComplexTerm) (env : ℕ → ℝ)
    (v : Fin (2 * n) → ℝ) :
    (quadraticBody n A).eval (prefixEnv v env) =
      star (vectorFromPrefix v) ⬝ᵥ (evalMatrix A env *ᵥ vectorFromPrefix v) := by
  have hs (i : Fin n) : (vectorVariable n i).eval (prefixEnv v env) = vectorFromPrefix v i := by
    apply Complex.ext
    · simp [vectorVariable, vectorFromPrefix, ComplexTerm.eval, prefixEnv,
        show (i : ℕ) < 2 * n by omega, TermData.var, Term.eval]
    · simp [vectorVariable, vectorFromPrefix, ComplexTerm.eval, prefixEnv,
        show n + (i : ℕ) < 2 * n by omega, TermData.var, Term.eval]
  have henv : prefixEnv v env ∘ (2 * n + ·) = env := by
    funext i
    simp [Function.comp_apply, prefixEnv, show ¬ 2 * n + i < 2 * n by omega]
  simp [quadraticBody, hs, henv, dotProduct, evalMatrix, mulVec]

/-- Positivity of a complex Hermitian matrix through all real and imaginary vector coordinates. -/
def psdFormula (n : ℕ) (A : Fin n → Fin n → ComplexTerm) : FormulaData :=
  conjunctionData (hermitianFormula n A) (closeAll (2 * n) (quadraticBody n A).nonnegFormula)

theorem psdFormula_holds (n : ℕ) (A : Fin n → Fin n → ComplexTerm) (env : ℕ → ℝ) :
    (psdFormula n A).raw.Holds env ↔ (evalMatrix A env).PosSemidef := by
  rw [psdFormula, AlgebraicCode.conjunction_holds, hermitianFormula_holds, closeAll_holds,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [ComplexTerm.nonnegFormula_holds, quadraticBody_eval]
  refine and_congr_right fun h => ?_
  constructor
  · intro hp z
    obtain ⟨v, rfl⟩ := vectorFromPrefix_surjective n z
    exact hp v
  · intro hp v
    exact hp _

end AdiabaticPositivity.QE
