import AdiabaticPositivity.ComplexQE

/-! # Polynomial evaluation and exact coefficient equations as compiled QE syntax -/

namespace AdiabaticPositivity.QE

open Matrix
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax
open RealAlgebraicEffective.FiniteQuantification

abbrev Rect (m n : ℕ) := Fin m → Fin n → ComplexTerm

noncomputable def evalRect {m n : ℕ} (X : Rect m n) (env : ℕ → ℝ) :
    Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => (X i j).eval env

theorem evalRect_apply {m n : ℕ} (X : Rect m n) (env : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    evalRect X env i j = (X i j).eval env := rfl

def rectZero (m n : ℕ) : Rect m n := fun _ _ => ComplexTerm.constant 0

def rectId (n : ℕ) : Rect n n := fun i j => ComplexTerm.constant (if i = j then 1 else 0)

def rectMul {m n k : ℕ} (X : Rect m n) (Y : Rect n k) : Rect m k :=
  fun i j => ComplexTerm.sum n fun p => (X i p).mul (Y p j)

@[simp]
theorem evalRect_mul {m n k : ℕ} (X : Rect m n) (Y : Rect n k) (env : ℕ → ℝ) :
    evalRect (rectMul X Y) env = evalRect X env * evalRect Y env := by
  ext i j
  simp [evalRect_apply, rectMul, Matrix.mul_apply]

@[simp]
theorem evalRect_id (n : ℕ) (env : ℕ → ℝ) : evalRect (rectId n) env = 1 := by
  ext i j
  by_cases h : i = j <;> simp [evalRect_apply, rectId, h, Matrix.one_apply]

@[simp]
theorem evalRect_zero (m n : ℕ) (env : ℕ → ℝ) : evalRect (rectZero m n) env = 0 := by
  ext i j
  simp [evalRect_apply, rectZero]

def rectEq {m n : ℕ} (X Y : Rect m n) : FormulaData :=
  allFinite m fun i => allFinite n fun j => ComplexTerm.eqFormula (X i j) (Y i j)

theorem rectEq_holds {m n : ℕ} (X Y : Rect m n) (env : ℕ → ℝ) :
    (rectEq X Y).raw.Holds env ↔ evalRect X env = evalRect Y env := by
  rw [rectEq, allFinite_holds]
  simp only [allFinite_holds, ComplexTerm.eqFormula_holds]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩

def rectConv {m n k : ℕ} (X : ℕ → Rect m n) (Y : ℕ → Rect n k) (r : ℕ) : Rect m k :=
  fun i j => ComplexTerm.sum (r + 1) fun s => rectMul (X s) (Y (r - s)) i j

theorem evalRect_conv {m n k : ℕ} (X : ℕ → Rect m n) (Y : ℕ → Rect n k)
    (r : ℕ) (env : ℕ → ℝ) :
    evalRect (rectConv X Y r) env = ∑ s ∈ Finset.range (r + 1),
      evalRect (X s) env * evalRect (Y (r - s)) env := by
  ext i j
  calc
    _ = ∑ s : Fin (r+1), (evalRect (X s) env * evalRect (Y (r-s)) env) i j := by
      simp [evalRect_apply, rectConv, rectMul, Matrix.mul_apply]
    _ = _ := by
      rw [Matrix.sum_apply]
      exact Fin.sum_univ_eq_sum_range (fun s : ℕ =>
        (evalRect (X s) env * evalRect (Y (r - s)) env) i j) (r + 1)

def termPow (x : ComplexTerm) : ℕ → ComplexTerm :=
  Nat.rec (ComplexTerm.constant 1) (fun _ prior => prior.mul x)

@[simp]
theorem termPow_eval (x : ComplexTerm) (k : ℕ) (env : ℕ → ℝ) :
    (termPow x k).eval env = (x.eval env)^k := by
  induction k with
  | zero => simp [termPow]
  | succ k ih =>
    change ((termPow x k).mul x).eval env = _
    rw [ComplexTerm.eval_mul, ih, pow_succ]

def polyRect {m n : ℕ} (q : ℕ) (x : ComplexTerm) (P : ℕ → Rect m n) : Rect m n :=
  fun i j => ComplexTerm.sum (q+1) fun k => (termPow x k).mul (P k i j)

theorem polyRect_eval {m n : ℕ} (q : ℕ) (x : ComplexTerm) (P : ℕ → Rect m n)
    (env : ℕ → ℝ) :
    evalRect (polyRect q x P) env =
      ∑ k ∈ Finset.range (q+1), (x.eval env)^k • evalRect (P k) env := by
  ext i j
  calc
    _ = ∑ k : Fin (q+1), (x.eval env)^(k : ℕ) * evalRect (P k) env i j := by
      simp [evalRect_apply, polyRect]
    _ = _ := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (x.eval env)^k * evalRect (P k) env i j) (q + 1)

def restrictTerms {m n : ℕ} (f : ℕ → ℕ) (X : Rect m n) : Rect m n :=
  fun i j => (X i j).rename f

theorem restrictTerms_eval {m n : ℕ} (f : ℕ → ℕ) (X : Rect m n) (env : ℕ → ℝ) :
    evalRect (restrictTerms f X) env = evalRect X (env ∘ f) := by
  ext i j
  simp [evalRect_apply, restrictTerms]

/-- Binding a fixed exact algebraic input coordinate to its real slot. -/
def assignCodes {n : ℕ} (codes : Fin n → Option AlgebraicCode.Code) : FormulaData :=
  allFinite n fun i => match codes i with
    | none => .imp .fals .fals
    | some a => atTerm a.formula (.var i)

theorem assignCodes_holds {n : ℕ} (codes : Fin n → Option AlgebraicCode.Code) (env : ℕ → ℝ) :
    (assignCodes codes).raw.Holds env ↔
      ∀ i a, codes i = some a → env i = AlgebraicCode.value a := by
  rw [assignCodes, allFinite_holds]
  constructor
  · intro h i a ha
    have hi := h i
    rw [ha] at hi
    exact (AlgebraicCode.code_at a (.var i) env).mp hi
  · intro h i
    cases hc : codes i with
    | none => exact False.elim
    | some a => exact (AlgebraicCode.code_at a (.var i) env).mpr (h i a hc)

/-- The checked QE is called literally on a finite constrained coordinate problem. -/
def decideCoordinates {n : ℕ} (codes : Fin n → Option AlgebraicCode.Code) (body : FormulaData) :
    Bool :=
  AlgebraicCode.decideFormula (close n (conjunctionData (assignCodes codes) body))

theorem decideCoordinates_correct {n : ℕ} (codes : Fin n → Option AlgebraicCode.Code)
    (body : FormulaData) :
    decideCoordinates codes body = true ↔
      ∃ x : Fin n → ℝ,
        (∀ i a, codes i = some a → x i = AlgebraicCode.value a) ∧
        body.raw.Holds (prefixEnv x (fun _ => 0)) := by
  rw [decideCoordinates, AlgebraicCode.decideFormula_correct, close_holds]
  simp only [AlgebraicCode.conjunction_holds, assignCodes_holds, prefixEnv, dif_pos (Fin.isLt _)]

open RealAlgebraicQE

/-- Actual decision and witness semantics in real-algebraic coordinates. -/
theorem decideCoordinates_algebraic_correct {n : ℕ} (codes : Fin n → Option AlgebraicCode.Code)
    (body : FormulaData) :
    decideCoordinates codes body = true ↔
      ∃ x : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x i)) ∧
        (∀ i a, codes i = some a → x i = AlgebraicCode.value a) ∧
        body.raw.Holds (prefixEnv x (fun _ => 0)) := by
  constructor
  · intro h
    let f := conjunctionData (assignCodes codes) body
    let q : PolynomialFormula ℚ n := PolynomialFormula.decode ∅
      (CompiledElimination.eliminate f).raw
    have hEnv (x : Fin n → ℝ) : parameterEnvironment (∅ : Finset ℚ) x =
        prefixEnv x (fun _ => 0) := by
      funext j
      simp [parameterEnvironment, coefficientAt, prefixEnv]
    have hSem (x : Fin n → ℝ) : q.Holds x ↔ f.raw.Holds (prefixEnv x (fun _ => 0)) := by
      rw [PolynomialFormula.holds_decode ∅ _ (CompiledElimination.eliminate_isQF f),
        hEnv, CompiledElimination.eliminate_holds]
    obtain ⟨x, ha, hf⟩ := (decideCoordinates_correct codes body).mp h
    have hs : ∃ y, q.Holds y := ⟨x, (hSem x).mpr
      ((AlgebraicCode.conjunction_holds _ _ _).mpr
        ⟨(assignCodes_holds _ _).mpr (by
          intro i a hcode
          simpa [prefixEnv, i.isLt] using ha i a hcode), hf⟩)⟩
    obtain ⟨y, hyalg, hy⟩ := exists_algebraic_vector q hs
    have hF := (AlgebraicCode.conjunction_holds _ _ _).mp ((hSem y).mp hy)
    refine ⟨y, hyalg, ?_, hF.2⟩
    intro i a hcode
    simpa [prefixEnv, i.isLt] using (assignCodes_holds _ _).mp hF.1 i a hcode
  · rintro ⟨x, -, hc, hB⟩
    exact (decideCoordinates_correct codes body).mpr ⟨x, hc, hB⟩

end AdiabaticPositivity.QE
