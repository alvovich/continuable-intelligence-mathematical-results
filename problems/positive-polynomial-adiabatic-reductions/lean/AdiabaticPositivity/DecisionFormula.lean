import AdiabaticPositivity.PhysicalQE
import AdiabaticPositivity.ChannelJets
import AdiabaticPositivity.PhysicalReduction

/-! # Exact quantified polynomial feasibility for the original adiabatic equations -/

namespace AdiabaticPositivity.QE

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax

/-- All five coefficient arrays, with the slow projection optional. -/
structure JetTerms (a b : ℕ) where
  full : ℕ → Rect b b
  inject : ℕ → Rect b a
  reduceGen : ℕ → Rect a a
  reduce : ℕ → Rect a b
  project : Option (ℕ → Rect b b)

def coefficientFormula {a b : ℕ} (p : ℕ) (T : JetTerms a b) : FormulaData :=
  allFinite (p + 1) fun k =>
    conjunctionData (rectEq (rectConv T.full T.inject k) (rectConv T.inject T.reduceGen k))
    (conjunctionData (rectEq (rectConv T.reduce T.inject k)
      (if (k : ℕ) = 0 then rectId a else rectZero a a))
      (match T.project with
        | none => .imp .fals .fals
        | some P => rectEq (rectConv T.inject T.reduce k) (P k)))

noncomputable def linears {a b : ℕ} (S : Shape a) (T : Shape b)
    (X : ℕ → Rect (size T) (size S)) (env : ℕ → ℝ) :
    ℕ → (BlockAlg (MatrixShape S) →ₗ[ℂ] BlockAlg (MatrixShape T)) :=
  fun k => (coordinates S T).symm (evalRect (X k) env)

noncomputable def continuousLinears {a b : ℕ} (S : Shape a) (T : Shape b)
    (X : ℕ → Rect (size T) (size S)) (env : ℕ → ℝ) :
    ℕ → BlockMap (MatrixShape S) (MatrixShape T) :=
  fun k => LinearMap.toContinuousLinearMap (linears S T X env k)

@[simp]
theorem coordinates_linears {a b : ℕ} (S : Shape a) (T : Shape b)
    (X : ℕ → Rect (size T) (size S)) (env : ℕ → ℝ) (k : ℕ) :
    coordinates S T (linears S T X env k) = evalRect (X k) env :=
  LinearEquiv.apply_symm_apply _ _

private theorem evaluate_conv_coordinates {a b c : ℕ} (S : Shape a) (T : Shape b) (U : Shape c)
    (X : ℕ → Rect (size U) (size T)) (Y : ℕ → Rect (size T) (size S))
    (env : ℕ → ℝ) (k : ℕ) :
    evalRect (rectConv X Y k) env =
      coordinates S U (convolution LinearMap.comp (linears T U X env) (linears S T Y env) k) := by
  rw [evalRect_conv, coordinates_convolution]
  simp only [convolution, Function.comp_apply, coordinates_linears]

private theorem coefficientOptional {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℂ A] [Module ℂ B] (p : ℕ)
    (L : ℕ → B →ₗ[ℂ] B) (J : ℕ → A →ₗ[ℂ] B) (G : ℕ → A →ₗ[ℂ] A)
    (R : ℕ → B →ₗ[ℂ] A) (P : Option (ℕ → B →ₗ[ℂ] B)) :
    ReducesWithProjection p L J G R P ↔
      SameJet p (convolution LinearMap.comp L J) (convolution LinearMap.comp J G) ∧
      SameJet p (convolution LinearMap.comp R J) (fun k => if k = 0 then LinearMap.id else 0) ∧
      match P with
        | none => True
        | some pJet => SameJet p (convolution LinearMap.comp J R) pJet := by
  cases P with
  | none =>
    constructor
    · rintro ⟨v,hv,ha,hb,hc⟩
      exact ⟨ha,hb,trivial⟩
    · rintro ⟨ha,hb,-⟩
      exact ⟨convolution LinearMap.comp J R, by simp, ha,hb,fun _ _ => rfl⟩
  | some P =>
    constructor
    · rintro ⟨v,hv,ha,hb,hc⟩
      exact ⟨ha,hb,(hv P rfl) ▸ hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨P, by simp, ha,hb,hc⟩

theorem coefficientFormula_holds {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (X : JetTerms (size S) (size T)) (env : ℕ → ℝ) :
    (coefficientFormula p X).raw.Holds env ↔
      ReducesWithProjection p (linears T T X.full env) (linears S T X.inject env)
        (linears S S X.reduceGen env) (linears T S X.reduce env)
        (X.project.map fun P => linears T T P env) := by
  rw [coefficientFormula, allFinite_holds, coefficientOptional]
  simp only [AlgebraicCode.conjunction_holds, rectEq_holds,
    evaluate_conv_coordinates S T T, evaluate_conv_coordinates S S T,
    evaluate_conv_coordinates S T S]
  have hzero (k : Fin (p + 1)) :
      evalRect (if (k : ℕ) = 0 then rectId (size S) else rectZero (size S) (size S)) env =
        coordinates S S (if (k : ℕ) = 0 then LinearMap.id else 0) := by
    split <;> simp [coordinates_id]
  simp only [hzero, (coordinates S T).injective.eq_iff, (coordinates S S).injective.eq_iff]
  cases hp : X.project with
  | none =>
    simp only [Option.map_none]
    constructor
    · intro h
      refine ⟨fun k hk => (h ⟨k, Nat.lt_succ_iff.mpr hk⟩).1, ?_, trivial⟩
      intro k hk
      exact (h ⟨k, Nat.lt_succ_iff.mpr hk⟩).2.1
    · rintro ⟨hL,hR,-⟩ k
      exact ⟨hL k (Nat.lt_succ_iff.mp k.isLt), hR k (Nat.lt_succ_iff.mp k.isLt), False.elim⟩
  | some P =>
    simp only [Option.map_some, rectEq_holds, evaluate_conv_coordinates T S T]
    have hProj (k : Fin (p + 1)) := coordinates_linears T T P env k
    simp only [← hProj, (coordinates T T).injective.eq_iff]
    constructor
    · intro h
      exact ⟨fun k hk => (h ⟨k,Nat.lt_succ_iff.mpr hk⟩).1,
        fun k hk => (h ⟨k,Nat.lt_succ_iff.mpr hk⟩).2.1,
        fun k hk => (h ⟨k,Nat.lt_succ_iff.mpr hk⟩).2.2⟩
    · rintro ⟨hL,hR,hP⟩ k
      have hk := Nat.lt_succ_iff.mp k.isLt
      exact ⟨hL k hk,hR k hk,hP k hk⟩

private def timeVariable : ComplexTerm := ⟨.var 0, .const 0⟩

def timePolynomial {m n : ℕ} (q : ℕ) (X : ℕ → Rect m n) : Rect m n :=
  polyRect q timeVariable (restrictTerms Nat.succ ∘ X)

theorem timePolynomial_eval {a b : ℕ} (S : Shape a) (T : Shape b) (q : ℕ)
    (X : ℕ → Rect (size T) (size S)) (env : ℕ → ℝ) (t : ℝ) :
    evalRect (timePolynomial q X) (cons t env) =
      coordinates S T (jet (continuousLinears S T X env) q t).toLinearMap := by
  rw [timePolynomial, polyRect_eval, jet]
  have henv : cons t env ∘ Nat.succ = env := by ext; rfl
  have ht : timeVariable.eval (cons t env) = Complex.ofReal t := by
    apply Complex.ext
    · rfl
    · simp [timeVariable, ComplexTerm.eval, TermData.const, Term.eval]
  let C : BlockMap (MatrixShape S) (MatrixShape T) ≃ₗ[ℂ]
      Matrix (Fin (size T)) (Fin (size S)) ℂ :=
    LinearMap.toContinuousLinearMap.symm.trans (coordinates S T)
  simp only [ht, Function.comp_apply, restrictTerms_eval, henv]
  change (∑ k ∈ Finset.range (q + 1), (Complex.ofReal t)^k • evalRect (X k) env) =
    C (∑ k ∈ Finset.range (q + 1), (t^k) • continuousLinears S T X env k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (t ^ k) • C (continuousLinears S T X env k) := by
      change (Complex.ofReal t)^k • evalRect (X k) env =
        (t ^ k) • coordinates S T (linears S T X env k)
      rw [coordinates_linears, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (fun z : ℂ => z • evalRect (X k) env) (Complex.ofReal_pow t k).symm
    _ = _ := (C.map_smul_of_tower (t ^ k) (continuousLinears S T X env k)).symm

private def intervalGuard (δ : TermData) : FormulaData :=
  conjunctionData (.imp (.lt (.var 0) (.const 0)) .fals)
    (.imp (.lt (RootEncoding.renameTerm Nat.succ δ) (.var 0)) .fals)

private def physicalBody {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR : Bool)
    (X : JetTerms (size S) (size T)) : FormulaData :=
  conjunctionData (channelFormula S T (timePolynomial (p + 1) X.inject))
    (conjunctionData (generatorFormula S (timePolynomial (p + 1) X.reduceGen))
      (if protectR then channelFormula T S (timePolynomial (p + 1) X.reduce)
       else .imp .fals .fals))

private theorem physicalBody_holds {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR : Bool) (X : JetTerms (size S) (size T)) (env : ℕ → ℝ) (t : ℝ) :
    (physicalBody S T p protectR X).raw.Holds (cons t env) ↔
      IsCPTP (jet (continuousLinears S T X.inject env) (p + 1) t) ∧
      IsCPTPSemigroupGenerator (jet (continuousLinears S S X.reduceGen env) (p + 1) t) ∧
      (protectR = true → IsCPTP (jet (continuousLinears T S X.reduce env) (p + 1) t)) := by
  rw [physicalBody, AlgebraicCode.conjunction_holds, AlgebraicCode.conjunction_holds,
    channelFormula_holds S T _ _ _ (timePolynomial_eval S T (p + 1) X.inject env t).symm,
    generatorFormula_holds S _ _ _ (timePolynomial_eval S S (p + 1) X.reduceGen env t).symm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases protectR
  · change (False → False) ↔ (false = true → _)
    simp
  · change (channelFormula T S (timePolynomial (p + 1) X.reduce)).raw.Holds (cons t env)
      ↔ (true = true → _)
    rw [channelFormula_holds T S _ _ _ (timePolynomial_eval T S (p + 1) X.reduce env t).symm]
    simp [IsCPTP]

def polynomialFormula {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR : Bool)
    (X : JetTerms (size S) (size T)) (δ : TermData) : FormulaData :=
  conjunctionData (coefficientFormula p X)
    (conjunctionData (.lt (.const 0) δ)
      (.all (.imp (intervalGuard δ) (physicalBody S T p protectR X))))

private theorem polynomial_guard (δ : TermData) (env : ℕ → ℝ) (t : ℝ) :
    (intervalGuard δ).raw.Holds (cons t env) ↔ 0 ≤ t ∧ t ≤ δ.raw.eval env := by
  rw [intervalGuard, AlgebraicCode.conjunction_holds]
  change ¬ t < (0 : ℤ) ∧ ¬ (RootEncoding.renameTerm Nat.succ δ).raw.eval (cons t env) < t ↔ _
  rw [RootEncoding.renameTerm_eval]
  simp only [Int.cast_zero, not_lt]
  rfl

theorem polynomialFormula_holds {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR : Bool)
    (X : JetTerms (size S) (size T)) (δ : TermData) (env : ℕ → ℝ) :
    (polynomialFormula S T p protectR X δ).raw.Holds env ↔
      ReducesWithProjection p (linears T T X.full env) (linears S T X.inject env)
        (linears S S X.reduceGen env) (linears T S X.reduce env)
        (X.project.map fun P => linears T T P env) ∧
      0 < δ.raw.eval env ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ δ.raw.eval env →
        IsCPTP (jet (continuousLinears S T X.inject env) (p + 1) t) ∧
        IsCPTPSemigroupGenerator (jet (continuousLinears S S X.reduceGen env) (p + 1) t) ∧
        (protectR = true → IsCPTP (jet (continuousLinears T S X.reduce env) (p + 1) t)) := by
  rw [polynomialFormula, AlgebraicCode.conjunction_holds, coefficientFormula_holds,
    AlgebraicCode.conjunction_holds]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · change (0 : ℤ) < δ.raw.eval env ↔ 0 < δ.raw.eval env
    rw [Int.cast_zero]
  · change (∀ t : ℝ, (intervalGuard δ).raw.Holds (cons t env) →
        (physicalBody S T p protectR X).raw.Holds (cons t env)) ↔ _
    simp only [polynomial_guard, physicalBody_holds, and_imp]

end AdiabaticPositivity.QE
