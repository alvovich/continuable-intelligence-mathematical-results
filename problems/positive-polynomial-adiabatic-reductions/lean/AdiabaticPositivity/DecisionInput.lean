import AdiabaticPositivity.DecisionFormula

/-! # Executable input slots for all map coefficients and the local interval -/

namespace AdiabaticPositivity.QE

open Matrix
open scoped Matrix.Norms.L2Operator
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax
open RealAlgebraicEffective.FiniteQuantification

/-- Five maps in the original adiabatic system, encoded in a fixed order. -/
abbrev MapTag := Fin 5

def rows (a b : ℕ) (j : MapTag) : ℕ := ![b,b,a,a,b] j

def cols (a b : ℕ) (j : MapTag) : ℕ := ![b,a,a,b,b] j

abbrev CoeffSlot (p a b : ℕ) :=
  Σ j : MapTag, Fin (p + 2) × Fin (rows a b j) × Fin (cols a b j) × Fin 2

def coeffCount (p a b : ℕ) : ℕ :=
  ∑ j : MapTag, (p + 2) * (rows a b j * (cols a b j * 2))

def coeffSlotEncoding (p a b : ℕ) : CoeffSlot p a b ≃ Fin (coeffCount p a b) :=
  (Equiv.sigmaCongrRight fun j : MapTag =>
    (Equiv.prodCongr (.refl (Fin (p + 2)))
      ((Equiv.prodCongr (.refl (Fin (rows a b j))) finProdFinEquiv).trans
        finProdFinEquiv)).trans finProdFinEquiv).trans finSigmaFinEquiv

def coefficientSlot (p a b : ℕ) (c : CoeffSlot p a b) :
    Fin (coeffCount p a b + 1) := (coeffSlotEncoding p a b c).castSucc

def termAtCoefficient (p a b : ℕ) (j : MapTag) (k : ℕ)
    (r : Fin (rows a b j)) (s : Fin (cols a b j)) (degree : ℕ) : ComplexTerm :=
  if hk : k < p + 2 ∧ k ≤ degree then
    ⟨.var (coefficientSlot p a b ⟨j,⟨k,hk.1⟩,r,s,0⟩),
      .var (coefficientSlot p a b ⟨j,⟨k,hk.1⟩,r,s,1⟩)⟩
  else ComplexTerm.constant 0

def termsFromSlots (p a b : ℕ) (protectR protectP : Bool) : JetTerms a b :=
  { full := fun k r s => termAtCoefficient p a b 0 k r s p
    inject := fun k r s => termAtCoefficient p a b 1 k r s (p + 1)
    reduceGen := fun k r s => termAtCoefficient p a b 2 k r s (p + 1)
    reduce := fun k r s => termAtCoefficient p a b 3 k r s (if protectR then p + 1 else p)
    project := if protectP then some (fun k r s => termAtCoefficient p a b 4 k r s p) else none }

/-- Input fixes any prescribed finite coefficient coordinates by actual exact algebraic codes. -/
def decideJetProblem {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR protectP : Bool)
    (codes : Fin (coeffCount p (size S) (size T) + 1) → Option AlgebraicCode.Code) : Bool :=
  decideCoordinates codes
    (polynomialFormula S T p protectR (termsFromSlots p (size S) (size T) protectR protectP)
      (.var (coeffCount p (size S) (size T))))

theorem decideJetProblem_correct {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool)
    (codes : Fin (coeffCount p (size S) (size T) + 1) → Option AlgebraicCode.Code) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Fin (coeffCount p (size S) (size T) + 1) → ℝ,
        (∀ i a, codes i = some a → x i = AlgebraicCode.value a) ∧
        let env := prefixEnv x (fun _ => 0)
        let X := termsFromSlots p (size S) (size T) protectR protectP
        let δ := x (Fin.last (coeffCount p (size S) (size T)))
        ReducesWithProjection p (linears T T X.full env) (linears S T X.inject env)
          (linears S S X.reduceGen env) (linears T S X.reduce env)
          (X.project.map fun Q => linears T T Q env) ∧
        0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          IsCPTP (jet (continuousLinears S T X.inject env) (p + 1) t) ∧
          IsCPTPSemigroupGenerator (jet (continuousLinears S S X.reduceGen env) (p + 1) t) ∧
          (protectR = true → IsCPTP (jet (continuousLinears T S X.reduce env) (p + 1) t)) := by
  rw [decideJetProblem, decideCoordinates_correct]
  apply exists_congr
  intro x
  rw [polynomialFormula_holds]
  have hδ : (TermData.var (coeffCount p (size S) (size T))).raw.eval
      (prefixEnv x (fun _ => 0)) = x (Fin.last (coeffCount p (size S) (size T))) := by
    change prefixEnv x (fun _ => 0) _ = _
    rw [prefixEnv, dif_pos (Nat.lt_succ_self _)]
    rfl
  rw [hδ]

/-- The same decision has witnesses over the real algebraic coefficient field. -/
theorem decideJetProblem_algebraic_correct {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool)
    (codes : Fin (coeffCount p (size S) (size T) + 1) → Option AlgebraicCode.Code) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Fin (coeffCount p (size S) (size T) + 1) → ℝ,
        (∀ i, IsAlgebraic ℚ (x i)) ∧
        (∀ i a, codes i = some a → x i = AlgebraicCode.value a) ∧
        let env := prefixEnv x (fun _ => 0)
        let X := termsFromSlots p (size S) (size T) protectR protectP
        let δ := x (Fin.last (coeffCount p (size S) (size T)))
        ReducesWithProjection p (linears T T X.full env) (linears S T X.inject env)
          (linears S S X.reduceGen env) (linears T S X.reduce env)
          (X.project.map fun Q => linears T T Q env) ∧
        0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          IsCPTP (jet (continuousLinears S T X.inject env) (p + 1) t) ∧
          IsCPTPSemigroupGenerator (jet (continuousLinears S S X.reduceGen env) (p + 1) t) ∧
          (protectR = true → IsCPTP (jet (continuousLinears T S X.reduce env) (p + 1) t)) := by
  rw [decideJetProblem, decideCoordinates_algebraic_correct]
  apply exists_congr
  intro x
  rw [polynomialFormula_holds]
  have hδ : (TermData.var (coeffCount p (size S) (size T))).raw.eval
      (prefixEnv x (fun _ => 0)) = x (Fin.last (coeffCount p (size S) (size T))) := by
    change prefixEnv x (fun _ => 0) _ = _
    rw [prefixEnv, dif_pos (Nat.lt_succ_self _)]
    rfl
  rw [hδ]

/-- Every allowed real algebraic assignment has an exact finite input form in the same carrier. -/
theorem encoded_algebraic_coefficients {n : ℕ} (x : Fin n → ℝ)
    (h : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ c : Fin n → AlgebraicCode.Code, ∀ i, AlgebraicCode.value (c i) = x i := by
  choose c hc using fun i => AlgebraicCoverage.code_complete (x i) (h i)
  exact ⟨c,hc⟩

/-- Reading every matrix coordinate from independent slots puts no restriction on witnesses. -/
theorem termSlots_surjective (p a b : ℕ)
    (Z : ∀ j : MapTag, Fin (p + 2) → Matrix (Fin (rows a b j)) (Fin (cols a b j)) ℂ)
    (δ : ℝ) :
    ∃ x : Fin (coeffCount p a b + 1) → ℝ,
      x (Fin.last (coeffCount p a b)) = δ ∧
      ∀ (j : MapTag) (k : Fin (p + 2)) (r : Fin (rows a b j)) (s : Fin (cols a b j)),
        (termAtCoefficient p a b j k r s (p + 1)).eval (prefixEnv x (fun _ => 0)) =
          Z j k r s := by
  let f (c : CoeffSlot p a b) : ℝ :=
    let z := Z c.1 c.2.1 c.2.2.1 c.2.2.2.1
    if c.2.2.2.2 = 0 then z.re else z.im
  let x (i : Fin (coeffCount p a b + 1)) : ℝ :=
    if h : i < coeffCount p a b then f ((coeffSlotEncoding p a b).symm ⟨i,h⟩) else δ
  have hread (c : CoeffSlot p a b) :
      prefixEnv x (fun _ => 0) (coefficientSlot p a b c) = f c := by
    rw [prefixEnv, dif_pos (coefficientSlot p a b c).isLt]
    simp only [coefficientSlot, Fin.val_castSucc, x, dif_pos (coeffSlotEncoding p a b c).isLt,
]
    exact congrArg f ((coeffSlotEncoding p a b).symm_apply_apply c)
  refine ⟨x, ?_, ?_⟩
  · simp [x]
  · intro j k r s
    have hk : (k : ℕ) < p + 2 ∧ (k : ℕ) ≤ p + 1 := ⟨k.isLt, Nat.lt_succ_iff.mp k.isLt⟩
    rw [termAtCoefficient, dif_pos hk]
    apply Complex.ext
    · change prefixEnv x (fun _ => 0) (coefficientSlot p a b ⟨j,k,r,s,0⟩) = _
      rw [hread]
      simp [f]
    · change prefixEnv x (fun _ => 0) (coefficientSlot p a b ⟨j,k,r,s,1⟩) = _
      rw [hread]
      norm_num [f]

end AdiabaticPositivity.QE
