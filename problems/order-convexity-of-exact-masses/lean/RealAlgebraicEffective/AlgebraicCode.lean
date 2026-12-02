import RealAlgebraicEffective.AlgebraicCodeSyntax
import RealAlgebraicEffective.CompiledEvaluation

/-! # Exact arithmetic on singleton formula codes

Only syntax and the existing rational QE are executable. The unique real value is a semantic
interpretation used exclusively in proofs. Inverse includes the zero branch explicitly.
-/

namespace RealAlgebraicEffective.AlgebraicCode
open LeanEval.ProgramVerification.RealClosedFieldQE
open CompiledSyntax AlgebraicCodeSyntax

def Denotes (f : FormulaData) (x : ℝ) : Prop := f.raw.Holds (cons x (fun _ => 0))

structure Code where
  formula : FormulaData
  unique : ∃! x : ℝ, Denotes formula x

noncomputable def value (a : Code) : ℝ := Classical.choose a.unique

theorem value_spec (a : Code) : Denotes a.formula (value a) :=
  (Classical.choose_spec a.unique).1

theorem denotes_iff (a : Code) (x : ℝ) : Denotes a.formula x ↔ x = value a := by
  constructor
  · exact (Classical.choose_spec a.unique).2 x
  · intro h; rw [h]; exact value_spec a

theorem code_at (a : Code) (t : TermData) (env : ℕ → ℝ) :
    (atTerm a.formula t).raw.Holds env ↔ t.raw.eval env = value a :=
  (atTerm_holds a.formula t env).trans (denotes_iff a _)

theorem conjunction_holds (a b : FormulaData) (env : ℕ → ℝ) :
    (conjunctionData a b).raw.Holds env ↔ a.raw.Holds env ∧ b.raw.Holds env :=
  ExecutableQE.conjunction_holds a.raw b.raw env

private theorem all_holds (f : FormulaData) (env : ℕ → ℝ) :
    (FormulaData.all f).raw.Holds env ↔ ∀ x, f.raw.Holds (cons x env) := Iff.rfl
private theorem imp_holds (f g : FormulaData) (env : ℕ → ℝ) :
    (FormulaData.imp f g).raw.Holds env ↔ (f.raw.Holds env → g.raw.Holds env) := Iff.rfl
private theorem eq_holds (a b : TermData) (env : ℕ → ℝ) :
    (FormulaData.eq a b).raw.Holds env ↔ a.raw.eval env = b.raw.eval env := Iff.rfl
private theorem lt_holds (a b : TermData) (env : ℕ → ℝ) :
    (FormulaData.lt a b).raw.Holds env ↔ a.raw.eval env < b.raw.eval env := Iff.rfl
private theorem var_eval (i : ℕ) (env : ℕ → ℝ) :
    (TermData.var i).raw.eval env = env i := rfl
private theorem const_eval (z : ℤ) (env : ℕ → ℝ) :
    (TermData.const z).raw.eval env = (z : ℝ) := rfl
private theorem mul_eval (a b : TermData) (env : ℕ → ℝ) :
    (TermData.mul a b).raw.eval env = a.raw.eval env * b.raw.eval env := rfl
private theorem neg_eval (a : TermData) (env : ℕ → ℝ) :
    (TermData.neg a).raw.eval env = -a.raw.eval env := rfl
private theorem or_holds (f g : FormulaData) (env : ℕ → ℝ) :
    (CompiledElimination.disjunction f g).raw.Holds env ↔ f.raw.Holds env ∨ g.raw.Holds env :=
  ExecutableQE.disjunction_holds f.raw g.raw env

def decideFormula (f : FormulaData) : Bool :=
  (evalFormulaData (fun _ => (0 : ℚ)) (CompiledElimination.eliminate f)).getD false

theorem decideFormula_correct (f : FormulaData) :
    decideFormula f = true ↔ f.raw.Holds (fun _ => 0) := by
  have he := evalFormulaData_correct (Rat.castHom ℝ) (Rat.cast_strictMono (K := ℝ))
    (fun _ => (0 : ℚ)) (CompiledElimination.eliminate f) (CompiledElimination.eliminate_isQF f)
  have hs := (evalFormulaData_isSome_iff (fun _ => (0 : ℚ))
    (CompiledElimination.eliminate f)).mpr (CompiledElimination.eliminate_isQF f)
  have he0 : (Rat.castHom ℝ) ∘ (fun _ : ℕ => (0 : ℚ)) = fun _ => 0 := by ext; simp
  rw [he0, CompiledElimination.eliminate_holds] at he
  unfold decideFormula
  cases hv : evalFormulaData (fun _ => (0 : ℚ)) (CompiledElimination.eliminate f) with
  | none => simp [hv] at hs
  | some b => cases b <;> simpa [hv] using he

def singletonFormula (f : FormulaData) : FormulaData :=
  conjunctionData (existsFormula (atTerm f (.var 0)))
    (.all (.all (.imp (atTerm f (.var 1)) (.imp (atTerm f (.var 0))
      (.eq (.var 1) (.var 0))))))

theorem singletonFormula_holds (f : FormulaData) :
    (singletonFormula f).raw.Holds (fun _ => 0) ↔ ∃! x, Denotes f x := by
  rw [singletonFormula, conjunction_holds, existsFormula_holds]
  simp only [all_holds, imp_holds, atTerm_holds, eq_holds, var_eval, cons]
  change (∃ x, Denotes f x) ∧ (∀ x y, Denotes f x → Denotes f y → x = y) ↔ _
  constructor
  · rintro ⟨⟨x, hx⟩, hu⟩; exact ⟨x, hx, fun y hy => (hu x y hx hy).symm⟩
  · rintro ⟨x, hx, hu⟩; exact ⟨⟨x, hx⟩, fun y z hy hz => (hu y hy).trans (hu z hz).symm⟩

/-- Validate finite formula input by the existing QE; no witness or uniqueness oracle is input. -/
def validate (f : FormulaData) : Option Code :=
  if h : decideFormula (singletonFormula f) = true then
    some ⟨f, (singletonFormula_holds f).mp ((decideFormula_correct _).mp h)⟩
  else none

theorem validate_isSome (f : FormulaData) :
    (validate f).isSome = true ↔ ∃! x, Denotes f x := by
  by_cases h : decideFormula (singletonFormula f) = true
  · rw [validate, dif_pos h]
    exact iff_of_true rfl ((singletonFormula_holds f).mp ((decideFormula_correct _).mp h))
  · rw [validate, dif_neg h]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hp
    exact h ((decideFormula_correct _).mpr ((singletonFormula_holds f).mpr hp))

def rationalFormula (q : ℚ) : FormulaData :=
  .eq (.mul (.const (q.den : ℤ)) (.var 0)) (.const q.num)

theorem rationalFormula_holds (q : ℚ) (x : ℝ) :
    Denotes (rationalFormula q) x ↔ x = (q : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def]; field_simp
  change ((q.den : ℤ) : ℝ) * x = (q.num : ℝ) ↔ _
  rw [Int.cast_natCast]
  constructor
  · intro h; exact mul_left_cancel₀ hd (h.trans hq.symm)
  · intro h; rw [h]; exact hq

def rational (q : ℚ) : Code :=
  ⟨rationalFormula q, by
    refine ⟨(q : ℝ), (rationalFormula_holds q _).mpr rfl, ?_⟩
    intro y hy; exact (rationalFormula_holds q y).mp hy⟩

theorem value_rational (q : ℚ) : value (rational q) = (q : ℝ) :=
  (rationalFormula_holds q _).mp (value_spec (rational q))

def binaryFormula (a b : Code) (t : TermData) : FormulaData :=
  existsFormula (existsFormula (conjunctionData (atTerm a.formula (.var 1))
    (conjunctionData (atTerm b.formula (.var 0)) (.eq (.var 2) t))))

theorem binaryFormula_holds (a b : Code) (t : TermData) (z : ℝ) :
    Denotes (binaryFormula a b t) z ↔
      z = t.raw.eval (cons (value b) (cons (value a) (cons z (fun _ => 0)))) := by
  unfold Denotes binaryFormula
  simp only [existsFormula_holds, conjunction_holds, code_at, eq_holds, var_eval, cons]
  simp

def add (a b : Code) : Code :=
  ⟨binaryFormula a b (.add (.var 1) (.var 0)), by
    have he (z : ℝ) : Denotes (binaryFormula a b (.add (.var 1) (.var 0))) z ↔
        z = value a + value b := binaryFormula_holds a b _ z
    exact ⟨_, (he _).mpr rfl, fun z hz => (he z).mp hz⟩⟩

def mul (a b : Code) : Code :=
  ⟨binaryFormula a b (.mul (.var 1) (.var 0)), by
    have he (z : ℝ) : Denotes (binaryFormula a b (.mul (.var 1) (.var 0))) z ↔
        z = value a * value b := binaryFormula_holds a b _ z
    exact ⟨_, (he _).mpr rfl, fun z hz => (he z).mp hz⟩⟩

theorem value_add (a b : Code) : value (add a b) = value a + value b :=
  (binaryFormula_holds a b _ _).mp (value_spec (add a b))
theorem value_mul (a b : Code) : value (mul a b) = value a * value b :=
  (binaryFormula_holds a b _ _).mp (value_spec (mul a b))

def negFormula (a : Code) : FormulaData :=
  existsFormula (conjunctionData (atTerm a.formula (.var 0)) (.eq (.var 1) (.neg (.var 0))))

theorem negFormula_holds (a : Code) (z : ℝ) : Denotes (negFormula a) z ↔ z = -value a := by
  unfold Denotes negFormula
  simp only [existsFormula_holds, conjunction_holds, code_at, eq_holds, var_eval, neg_eval, cons]
  simp

def neg (a : Code) : Code :=
  ⟨negFormula a, by
    exact ⟨_, (negFormula_holds a _).mpr rfl, fun z hz => (negFormula_holds a z).mp hz⟩⟩

theorem value_neg (a : Code) : value (neg a) = -value a :=
  (negFormula_holds a _).mp (value_spec (neg a))

def inverseFormula (a : Code) : FormulaData :=
  existsFormula (conjunctionData (atTerm a.formula (.var 0))
    (CompiledElimination.disjunction
      (conjunctionData (.eq (.var 0) (.const 0)) (.eq (.var 1) (.const 0)))
      (.eq (.mul (.var 0) (.var 1)) (.const 1))))

theorem inverseFormula_holds (a : Code) (z : ℝ) :
    Denotes (inverseFormula a) z ↔ z = (value a)⁻¹ := by
  unfold Denotes inverseFormula
  simp only [existsFormula_holds, conjunction_holds, code_at, or_holds, eq_holds,
    var_eval, mul_eval, const_eval, cons, Int.cast_zero, Int.cast_one]
  have he : ((value a = 0 ∧ z = 0) ∨ value a * z = 1) ↔ z = (value a)⁻¹ := by
    by_cases ha : value a = 0
    · simp [ha]
    · simp only [ha, false_and, false_or, mul_eq_one_iff_inv_eq₀ ha, eq_comm]
  simpa only [exists_eq_left] using he

def inv (a : Code) : Code :=
  ⟨inverseFormula a, by
    exact ⟨_, (inverseFormula_holds a _).mpr rfl, fun z hz => (inverseFormula_holds a z).mp hz⟩⟩

theorem value_inv (a : Code) : value (inv a) = (value a)⁻¹ :=
  (inverseFormula_holds a _).mp (value_spec (inv a))

def comparisonFormula (a b : Code) (equal : Bool) : FormulaData :=
  existsFormula (existsFormula (conjunctionData (atTerm a.formula (.var 1))
    (conjunctionData (atTerm b.formula (.var 0))
      (if equal then .eq (.var 1) (.var 0) else .lt (.var 1) (.var 0)))))

def equal (a b : Code) : Bool := decideFormula (comparisonFormula a b true)
def less (a b : Code) : Bool := decideFormula (comparisonFormula a b false)

theorem equal_correct (a b : Code) : equal a b = true ↔ value a = value b := by
  rw [equal, decideFormula_correct]
  simp only [comparisonFormula, ↓reduceIte, existsFormula_holds, conjunction_holds,
    code_at, eq_holds, var_eval, cons]
  simp

theorem less_correct (a b : Code) : less a b = true ↔ value a < value b := by
  rw [less, decideFormula_correct]
  simp only [comparisonFormula, Bool.false_eq_true, ↓reduceIte, existsFormula_holds,
    conjunction_holds, code_at, lt_holds, var_eval, cons]
  simp

end RealAlgebraicEffective.AlgebraicCode
