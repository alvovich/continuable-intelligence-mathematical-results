import RealAlgebraicEffective.Representation

/-! # Exact reification with arbitrary real quantifier nesting

Only finite syntax and the explicit coefficient list are manipulated by the compiler.
The real quantified meaning is preserved for every free-variable valuation. This is
input reification, not quantifier elimination.
-/

namespace RealAlgebraicEffective

open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicQE

inductive FormulaCode (A : Type*) : ℕ → Type _ where
  | lt {n} : PolynomialCode A n → FormulaCode A n
  | eq {n} : PolynomialCode A n → FormulaCode A n
  | fals {n} : FormulaCode A n
  | imp {n} : FormulaCode A n → FormulaCode A n → FormulaCode A n
  | all {n} : FormulaCode A (n + 1) → FormulaCode A n

namespace FormulaCode

variable {A : Type*} {n : ℕ}

noncomputable def coefficients : {n : ℕ} → FormulaCode A n → List A
  | _, .lt p | _, .eq p => p.coefficients
  | _, .fals => []
  | _, .imp p q => p.coefficients ++ q.coefficients
  | _, .all p => p.coefficients

noncomputable def formula [DecidableEq A] (C : List A) : {n : ℕ} → FormulaCode A n → Formula
  | _, .lt p => .lt (p.term C) (.const 0)
  | _, .eq p => .eq (p.term C) (.const 0)
  | _, .fals => .fals
  | _, .imp p q => .imp (p.formula C) (q.formula C)
  | _, .all p => .all (p.formula C)

noncomputable def meaning [CommRing A] : {n : ℕ} → FormulaCode A n → QuantifiedFormula A n
  | _, .lt p => .atom (.lt p.polynomial)
  | _, .eq p => .atom (.eq p.polynomial)
  | _, .fals => .atom .fals
  | _, .imp p q => .imp p.meaning q.meaning
  | _, .all p => .all p.meaning

/-- Every existing semantic polynomial formula has a finite exact representation.
This is representational completeness, not a classical witness disguised as a producer. -/
theorem exists_code [CommRing A] [Algebra A ℝ] (p : QuantifiedFormula A n) :
    ∃ q : FormulaCode A n, ∀ x, q.meaning.Holds x ↔ p.Holds x := by
  have hq {n : ℕ} (p : PolynomialFormula A n) :
      ∃ q : FormulaCode A n, ∀ x, q.meaning.Holds x ↔ p.Holds x := by
    induction p with
    | lt p =>
      obtain ⟨q, hq⟩ := PolynomialCode.exists_code p
      exact ⟨.lt q, fun x => by simp [meaning, QuantifiedFormula.Holds, hq]⟩
    | eq p =>
      obtain ⟨q, hq⟩ := PolynomialCode.exists_code p
      exact ⟨.eq q, fun x => by simp [meaning, QuantifiedFormula.Holds, hq]⟩
    | fals => exact ⟨.fals, fun _ => Iff.rfl⟩
    | imp p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨.imp a b, fun x => imp_congr (ha x) (hb x)⟩
  induction p with
  | atom p => exact hq p
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.imp a b, fun x => imp_congr (ha x) (hb x)⟩
  | all p hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨.all a, fun x => forall_congr' (fun y => ha (Fin.cons y x))⟩

end FormulaCode

theorem tableEnvironment_cons {A : Type*} [Zero A] {n : ℕ}
    (C : List A) (x : Fin n → A) (y : A) :
    tableEnvironment C (Fin.cons y x) = fun j =>
      match j with
      | 0 => y
      | j + 1 => tableEnvironment C x j := by
  funext j
  cases j with
  | zero => simp [tableEnvironment]
  | succ j =>
    by_cases hj : j < n
    · simp [tableEnvironment, hj, Fin.cons]
    · simp [tableEnvironment, hj, Nat.succ_sub_succ_eq_sub]

namespace FormulaCode

variable {A : Type*} [CommRing A] [DecidableEq A] [Algebra A ℝ] {n : ℕ}

theorem formula_correct (p : FormulaCode A n) (C : List A)
    (hC : ∀ a ∈ p.coefficients, a ∈ C) (x : Fin n → ℝ) :
    (p.formula C).Holds (tableEnvironment (C.map (algebraMap A ℝ)) x) ↔
      p.meaning.Holds x := by
  induction p with
  | lt p =>
    change (p.term C).eval (tableEnvironment (C.map (algebraMap A ℝ)) x) < (0 : ℤ) ↔ _
    rw [p.term_correct C hC]
    simp only [meaning, QuantifiedFormula.Holds, PolynomialFormula.Holds, Int.cast_zero]
  | eq p =>
    change (p.term C).eval (tableEnvironment (C.map (algebraMap A ℝ)) x) = (0 : ℤ) ↔ _
    rw [p.term_correct C hC]
    simp only [meaning, QuantifiedFormula.Holds, PolynomialFormula.Holds, Int.cast_zero]
  | fals => rfl
  | imp p q hp hq =>
    exact imp_congr
      (hp (fun a ha => hC a (List.mem_append_left _ ha)) x)
      (hq (fun a ha => hC a (List.mem_append_right _ ha)) x)
  | all p hp =>
    change (∀ y : ℝ, (p.formula C).Holds
      (cons y (tableEnvironment (C.map (algebraMap A ℝ)) x))) ↔ _
    apply forall_congr'
    intro y
    have hc : tableEnvironment (C.map (algebraMap A ℝ)) (Fin.cons y x) =
        cons y (tableEnvironment (C.map (algebraMap A ℝ)) x) := tableEnvironment_cons _ _ _
    rw [← hc]
    exact hp hC (Fin.cons y x)

noncomputable def reify (p : FormulaCode A n) : List A × Formula :=
  (p.coefficients, p.formula p.coefficients)

theorem reify_correct (p : FormulaCode A n) (x : Fin n → ℝ) :
    p.reify.2.Holds (tableEnvironment (p.reify.1.map (algebraMap A ℝ)) x) ↔
      p.meaning.Holds x := p.formula_correct p.coefficients (fun _ h => h) x

end FormulaCode
end RealAlgebraicEffective
