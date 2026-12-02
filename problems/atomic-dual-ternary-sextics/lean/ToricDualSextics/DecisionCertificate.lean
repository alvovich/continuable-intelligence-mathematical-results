import ToricDualSextics.Gram
import RealAlgebraicEffective.AlgebraicCoverage
import RealAlgebraicEffective.FiniteQuantification

/-! # Exact real-algebraic decision for the fixed lifted certificate -/

open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax
open scoped BigOperators

namespace ToricDualSextics

open RealAlgebraicEffective.FiniteQuantification

/-- The exact polynomial certificate for the actual moment matrix. -/
def Atomic46 (M : GramMatrix) : Prop :=
  ∃ w : Fin 46 → ℝ, ∃ p : Fin 46 → Coords ℝ,
    (∀ k, 0 ≤ w k) ∧
    (∀ k, Equations (p k) ∧ ∑ i, p k i ^ 2 = 1) ∧
    ∀ i j, M i j = ∑ k, w k * (p k i * p k j)

private def slot (k : Fin 46) (i : Fin 11) : Fin (46 * 11) :=
  finProdFinEquiv (k, i)

private def weightTerm (k : Fin 46) : TermData := .var (slot k 0).val

private def coordTerm (k : Fin 46) (i : Fin 10) : TermData := .var (slot k i.succ).val

private def sqTerm (p : TermData) : TermData := .mul p p

private def cubeTerm (p : TermData) : TermData := .mul (.mul p p) p

private theorem sqTerm_eval (x : TermData) (env : ℕ → ℝ) :
    (sqTerm x).raw.eval env = (x.raw.eval env)^2 := by
  change x.raw.eval env * x.raw.eval env = _
  rw [pow_two]

private theorem cubeTerm_eval (x : TermData) (env : ℕ → ℝ) :
    (cubeTerm x).raw.eval env = (x.raw.eval env)^3 := by
  change x.raw.eval env * x.raw.eval env * x.raw.eval env = _
  ring

private def listAdd : List TermData → TermData :=
  List.foldr TermData.add (.const 0)

private theorem listAdd_eval (xs : List TermData) (env : ℕ → ℝ) :
    (listAdd xs).raw.eval env = (xs.map fun x => x.raw.eval env).sum := by
  induction xs with
  | nil =>
    change ((0 : ℤ) : ℝ) = 0
    exact Int.cast_zero
  | cons x xs ih =>
    change x.raw.eval env + (listAdd xs).raw.eval env = _
    rw [ih]
    rfl

private def finiteAdd {n : ℕ} (f : Fin n → TermData) : TermData :=
  listAdd (List.ofFn f)

private theorem finiteAdd_eval {n : ℕ} (f : Fin n → TermData) (env : ℕ → ℝ) :
    (finiteAdd f).raw.eval env = ∑ i, (f i).raw.eval env := by
  rw [finiteAdd, listAdd_eval, List.map_ofFn, List.sum_ofFn]
  rfl

private def prefixPoint (env : ℕ → ℝ) (k : Fin 46) : Coords ℝ :=
  fun i => env (slot k i.succ).val

private def prefixWeight (env : ℕ → ℝ) (k : Fin 46) : ℝ := env (slot k 0).val

private def pointConstraint (k : Fin 46) : FormulaData :=
  let p := coordTerm k
  conjoin [
    .imp (.lt (weightTerm k) (.const 0)) .fals,
    .eq (finiteAdd fun i => sqTerm (p i)) (.const 1),
    .eq (.mul (p 0) (p 3)) (sqTerm (p 1)),
    .eq (.mul (p 0) (p 4)) (.mul (p 1) (p 2)),
    .eq (.mul (p 0) (p 5)) (sqTerm (p 2)),
    .eq (.mul (sqTerm (p 0)) (p 6)) (cubeTerm (p 1)),
    .eq (.mul (p 0) (sqTerm (p 6))) (cubeTerm (p 3)),
    .eq (.mul (p 3) (p 5)) (sqTerm (p 4))
  ]

private theorem pointConstraint_holds (k : Fin 46) (env : ℕ → ℝ) :
    (pointConstraint k).raw.Holds env ↔
      0 ≤ prefixWeight env k ∧ Equations (prefixPoint env k) ∧
        (∑ i, prefixPoint env k i ^ 2) = 1 := by
  have tMul (a b : TermData) :
      (TermData.mul a b).raw.eval env = a.raw.eval env * b.raw.eval env := rfl
  have tEq (a b : TermData) :
      (FormulaData.eq a b).raw.Holds env ↔ a.raw.eval env = b.raw.eval env := Iff.rfl
  have wTest :
      (FormulaData.imp (.lt (weightTerm k) (.const 0)) .fals).raw.Holds env
        ↔ 0 ≤ prefixWeight env k := by
    change (¬ prefixWeight env k < ((0 : ℤ) : ℝ)) ↔ _
    simpa only [Int.cast_zero] using (not_lt : ¬ prefixWeight env k < 0 ↔ _)
  have ep (i : Fin 10) : (coordTerm k i).raw.eval env = prefixPoint env k i := rfl
  have zeroOne : (TermData.const 1).raw.eval env = 1 := by
    change ((1 : ℤ) : ℝ) = 1
    exact Int.cast_one
  simp only [pointConstraint, conjoin_holds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, wTest, tMul, tEq, sqTerm_eval,
    cubeTerm_eval, finiteAdd_eval, ep, zeroOne, Equations, and_assoc]
  tauto

private def entryTerm (i j : Fin 10) : TermData :=
  finiteAdd (fun k => .mul (weightTerm k) (.mul (coordTerm k i) (coordTerm k j)))

private theorem entryTerm_eval (env : ℕ → ℝ) (i j : Fin 10) :
    (entryTerm i j).raw.eval env =
      ∑ k, prefixWeight env k * (prefixPoint env k i * prefixPoint env k j) := by
  rw [entryTerm, finiteAdd_eval]
  rfl

private def matrixConstraint (m : Fin 10 → Fin 10 → AlgebraicCode.Code)
    (i j : Fin 10) : FormulaData := atTerm (m i j).formula (entryTerm i j)

private theorem matrixConstraint_holds (m : Fin 10 → Fin 10 → AlgebraicCode.Code)
    (env : ℕ → ℝ) (i j : Fin 10) :
    (matrixConstraint m i j).raw.Holds env ↔
      AlgebraicCode.value (m i j) =
        ∑ k, prefixWeight env k * (prefixPoint env k i * prefixPoint env k j) := by
  rw [matrixConstraint, AlgebraicCode.code_at, entryTerm_eval, eq_comm]

/-- The closed sentence submitted to the existing executable real QE. -/
def atomicFormula (m : Fin 10 → Fin 10 → AlgebraicCode.Code) : FormulaData :=
  close (46 * 11) (conjoin ((List.ofFn pointConstraint) ++
    (List.ofFn fun ij : Fin (10 * 10) =>
      let p := (finProdFinEquiv (m := 10) (n := 10)).symm ij
      matrixConstraint m p.1 p.2)))

private theorem atomicFormula_holds (m : Fin 10 → Fin 10 → AlgebraicCode.Code) :
    (atomicFormula m).raw.Holds (fun _ => 0) ↔
      Atomic46 (Matrix.of fun i j => AlgebraicCode.value (m i j)) := by
  rw [atomicFormula, close_holds]
  constructor
  · rintro ⟨x, hx⟩
    let e := prefixEnv x (fun _ => 0)
    let w := prefixWeight e
    let p := prefixPoint e
    have hpoint (k : Fin 46) := (pointConstraint_holds k e).mp
      (conjoin_holds _ e |>.mp hx _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    refine ⟨w, p, fun k => (hpoint k).1, fun k => (hpoint k).2, ?_⟩
    intro i j
    apply (matrixConstraint_holds m e i j).mp
    apply (conjoin_holds _ e).mp hx
    apply List.mem_append_right
    apply List.mem_ofFn.mpr
    exact ⟨finProdFinEquiv (i, j), by simp⟩
  · rintro ⟨w, p, hw, hp, hm⟩
    let x : Fin (46 * 11) → ℝ := fun j =>
      let a := (finProdFinEquiv (m := 46) (n := 11)).symm j
      a.2.cases (w a.1) (p a.1)
    let e := prefixEnv x (fun _ => 0)
    have heW (k : Fin 46) : prefixWeight e k = w k := by
      simp [e, x, prefixWeight, slot, prefixEnv]
    have heP (k : Fin 46) : prefixPoint e k = p k := by
      funext i
      simp [e, x, prefixPoint, slot, prefixEnv]
    refine ⟨x, (conjoin_holds _ e).mpr ?_⟩
    intro clause hclause
    rcases List.mem_append.mp hclause with h | h
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
      apply (pointConstraint_holds k e).2
      simpa only [heW, heP] using And.intro (hw k) (hp k)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      apply (matrixConstraint_holds m e _ _).2
      simpa only [heW, heP, Matrix.of_apply] using hm _ _

def decideAtomic46 (m : Fin 10 → Fin 10 → AlgebraicCode.Code) : Bool :=
  AlgebraicCode.decideFormula (atomicFormula m)

theorem decideAtomic46_correct (m : Fin 10 → Fin 10 → AlgebraicCode.Code) :
    decideAtomic46 m = true ↔ Atomic46 (Matrix.of fun i j => AlgebraicCode.value (m i j)) := by
  rw [decideAtomic46, AlgebraicCode.decideFormula_correct, atomicFormula_holds]

end ToricDualSextics
