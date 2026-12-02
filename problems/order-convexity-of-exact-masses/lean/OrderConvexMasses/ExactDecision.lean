import OrderConvexMasses.Decision

/-! # Exact inputs and the Boolean decision on the original finite mass sets -/

namespace OrderConvexMasses.Syntax

open Matrix
open scoped ComplexOrder MatrixOrder
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax
open RealAlgebraicEffective.FiniteQuantification
open AdiabaticPositivity.QE

abbrev TestEntries (k s q : ℕ) := k * (s * (q * q))

def testSlot (k s q : ℕ) : Fin k × Fin s × Fin q × Fin q ≃ Fin (TestEntries k s q) :=
  (Equiv.prodCongr (.refl (Fin k)) (matrixSlot s q)).trans finProdFinEquiv

def inputTestTerms (k s q : ℕ) (j : Fin k) (i : Fin s) : Rect q q :=
  fun a b => arrayTerm 0 (testSlot k s q (j,i,a,b))

def inputDataTerms (k s q : ℕ) (j : Fin k) : TermData := .var (TestEntries k s q * 2 + j)

abbrev ExactInput (k s q : ℕ) := Fin (TestEntries k s q * 2 + k) → AlgebraicCode.Code

noncomputable def inputTests {k s q : ℕ} (c : ExactInput k s q) (j : Fin k) (i : Fin s) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun a b => readArray (fun x => AlgebraicCode.value (c (x.castAdd k)))
    (testSlot k s q (j,i,a,b))

noncomputable def inputValues {k s q : ℕ} (c : ExactInput k s q) (j : Fin k) : ℝ :=
  AlgebraicCode.value (c (Fin.natAdd (TestEntries k s q * 2) j))

private theorem inputTests_eval {k s q : ℕ} (c : ExactInput k s q) (j : Fin k) (i : Fin s) :
    evalRect (inputTestTerms k s q j i) (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0)) =
      inputTests c j i := by
  ext a b
  apply Complex.ext
  · let slot := (finProdFinEquiv (testSlot k s q (j,i,a,b), (0 : Fin 2)) :
      Fin (TestEntries k s q * 2)).castAdd k
    change prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0) (0 + (slot : ℕ)) = _
    rw [Nat.zero_add, prefixEnv_own]
    rfl
  · let slot := (finProdFinEquiv (testSlot k s q (j,i,a,b), (1 : Fin 2)) :
      Fin (TestEntries k s q * 2)).castAdd k
    change prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0) (0 + (slot : ℕ)) = _
    rw [Nat.zero_add, prefixEnv_own]
    rfl

private theorem inputValues_eval {k s q : ℕ} (c : ExactInput k s q) (j : Fin k) :
    (inputDataTerms k s q j).raw.eval (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0)) =
      inputValues c j := by
  change prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0)
    ((Fin.natAdd (TestEntries k s q * 2) j : Fin (TestEntries k s q * 2 + k)) : ℕ) = _
  rw [prefixEnv_own]
  rfl

/-- The checked quantifier eliminator computes whether the exact mass set is order convex. -/
def decideOrderConvex {k s q : ℕ} (c : ExactInput k s q) (i₀ : Fin s) : Bool :=
  !(decideCoordinates (some ∘ c) (failureFormula (inputTestTerms k s q) (inputDataTerms k s q) i₀))

private theorem decideFailure_correct {k s q : ℕ} (c : ExactInput k s q) (i₀ : Fin s) :
    decideCoordinates (some ∘ c) (failureFormula (inputTestTerms k s q) (inputDataTerms k s q) i₀)
      = true ↔ ¬ OrderConvex (massSet (inputTests c) (inputValues c) i₀) := by
  rw [decideCoordinates_correct]
  constructor
  · rintro ⟨x,hx,h⟩
    have hX : x = AlgebraicCode.value ∘ c := funext fun i => hx i (c i) rfl
    subst x
    rwa [failureFormula_holds, show (fun j i =>
      evalRect (inputTestTerms k s q j i) (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0))) =
        inputTests c from funext (fun j => funext (inputTests_eval c j)),
      show (fun j => (inputDataTerms k s q j).raw.eval
        (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0))) = inputValues c from
        funext (inputValues_eval c)] at h
  · intro h
    refine ⟨AlgebraicCode.value ∘ c, ?_, ?_⟩
    · intro i a ha
      exact congrArg AlgebraicCode.value (Option.some.inj ha)
    · rw [failureFormula_holds, show (fun j i =>
        evalRect (inputTestTerms k s q j i) (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0))) =
          inputTests c from funext (fun j => funext (inputTests_eval c j)),
        show (fun j => (inputDataTerms k s q j).raw.eval
          (prefixEnv (AlgebraicCode.value ∘ c) (fun _ => 0))) = inputValues c from
          funext (inputValues_eval c)]
      exact h

theorem decideOrderConvex_correct {k s q : ℕ} (c : ExactInput k s q) (i₀ : Fin s) :
    decideOrderConvex c i₀ = true ↔ OrderConvex (massSet (inputTests c) (inputValues c) i₀) := by
  classical
  rw [decideOrderConvex, Bool.not_eq_true_eq_eq_false, ← Bool.eq_false_eq_not_eq_true,
    decideFailure_correct]
  exact not_not

theorem exactInput_exists {k s q : ℕ} (F : Fin k → Fin s → Matrix (Fin q) (Fin q) ℂ)
    (y : Fin k → ℝ) (hre : ∀ j i a b, IsAlgebraic ℚ (F j i a b).re)
    (him : ∀ j i a b, IsAlgebraic ℚ (F j i a b).im) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ c : ExactInput k s q, inputTests c = F ∧ inputValues c = y := by
  let x (i : Fin (TestEntries k s q * 2)) : ℝ :=
    let entry := finProdFinEquiv.symm i
    let t := (testSlot k s q).symm entry.1
    let v := F t.1 t.2.1 t.2.2.1 t.2.2.2
    if entry.2 = 0 then v.re else v.im
  have hx : ∀ i, IsAlgebraic ℚ (x i) := by
    intro i
    dsimp [x]
    split
    · exact hre _ _ _ _
    · exact him _ _ _ _
  choose X hX using fun i => AlgebraicCoverage.code_complete (x i) (hx i)
  choose Y hY using fun i => AlgebraicCoverage.code_complete (y i) (hy i)
  refine ⟨Fin.addCases X Y,?_,?_⟩
  · funext j i
    ext a b
    apply Complex.ext
    · simp only [inputTests, readArray, Fin.addCases_left, hX, x,
        Equiv.symm_apply_apply, if_true]
    · have h : (1 : Fin 2) ≠ 0 := by decide
      simp only [inputTests, readArray, Fin.addCases_left, hX, x,
        Equiv.symm_apply_apply, h, if_false]
  · funext j
    simp only [inputValues, Fin.addCases_right, hY]

theorem exists_algebraic_orderConvex_decision {k s q : ℕ}
    (F : Fin k → Fin s → Matrix (Fin q) (Fin q) ℂ) (y : Fin k → ℝ) (i₀ : Fin s)
    (hre : ∀ j i a b, IsAlgebraic ℚ (F j i a b).re)
    (him : ∀ j i a b, IsAlgebraic ℚ (F j i a b).im) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ c : ExactInput k s q, inputTests c = F ∧ inputValues c = y ∧
      (decideOrderConvex c i₀ = true ↔ OrderConvex (massSet F y i₀)) := by
  obtain ⟨c,hF,hy'⟩ := exactInput_exists F y hre him hy
  exact ⟨c,hF,hy',by simpa only [hF,hy'] using decideOrderConvex_correct c i₀⟩

end OrderConvexMasses.Syntax
