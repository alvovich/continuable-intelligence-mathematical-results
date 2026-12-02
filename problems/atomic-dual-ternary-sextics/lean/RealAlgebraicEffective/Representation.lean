import RealAlgebraicEffective.Evaluation

/-! # Finite exact polynomial data

The input is a finite ring expression over the declared coefficient representation. Its
interpretation is a genuine multivariate polynomial. Reification uses the expression's
ordered coefficient list, including repetitions; it needs neither `Fintype.equivFin` nor
an existential polynomial-term witness. Equality is used only to locate a coefficient in
that explicit list, never to search for a proof or for a quantifier-elimination result.
-/

namespace RealAlgebraicEffective

open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicQE

/-- Finite exact input syntax; no normalization or generic-position restriction. -/
inductive PolynomialCode (A : Type*) (n : ℕ) where
  | coeff : A → PolynomialCode A n
  | var : Fin n → PolynomialCode A n
  | add : PolynomialCode A n → PolynomialCode A n → PolynomialCode A n
  | mul : PolynomialCode A n → PolynomialCode A n → PolynomialCode A n
  | neg : PolynomialCode A n → PolynomialCode A n

namespace PolynomialCode

variable {A : Type*} {n : ℕ}

noncomputable def coefficients : PolynomialCode A n → List A
  | .coeff a => [a]
  | .var _ => []
  | .add p q | .mul p q => p.coefficients ++ q.coefficients
  | .neg p => p.coefficients

/-- Semantic polynomial, separate from the data producer. -/
noncomputable def polynomial [CommRing A] : PolynomialCode A n → MvPolynomial (Fin n) A
  | .coeff a => .C a
  | .var i => .X i
  | .add p q => p.polynomial + q.polynomial
  | .mul p q => p.polynomial * q.polynomial
  | .neg p => -p.polynomial

/-- The data representation covers every genuine polynomial, at arbitrary degree. -/
theorem exists_code [CommRing A] (p : MvPolynomial (Fin n) A) :
    ∃ c : PolynomialCode A n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a, rfl⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨.add a b, rfl⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨.mul a (.var i), rfl⟩

/-- Compile from a supplied ordered coefficient table into the existing integer syntax. -/
noncomputable def term [DecidableEq A] (C : List A) : PolynomialCode A n → Term
  | .coeff a => .var (n + C.idxOf a)
  | .var i => .var i.val
  | .add p q => .add (p.term C) (q.term C)
  | .mul p q => .mul (p.term C) (q.term C)
  | .neg p => .neg (p.term C)

end PolynomialCode

/-- An explicitly ordered coefficient table followed after the actual free variables. -/
def tableEnvironment {A : Type*} [Zero A] {n : ℕ}
    (C : List A) (x : Fin n → A) (j : ℕ) : A :=
  if h : j < n then x ⟨j, h⟩ else (C[j - n]?).getD 0

theorem tableEnvironment_variable {A : Type*} [Zero A] {n : ℕ}
    (C : List A) (x : Fin n → A) (i : Fin n) :
    tableEnvironment C x i.val = x i := by simp [tableEnvironment, i.isLt]

theorem tableEnvironment_coefficient {A : Type*} [Zero A] [DecidableEq A] {n : ℕ}
    (C : List A) (x : Fin n → A) (a : A) (ha : a ∈ C) :
    tableEnvironment C x (n + C.idxOf a) = a := by
  simp [tableEnvironment, List.getElem?_idxOf ha]

theorem tableEnvironment_map {A : Type*} [Ring A] (e : A →+* ℝ) {n : ℕ}
    (C : List A) (x : Fin n → A) :
    e ∘ tableEnvironment C x = tableEnvironment (C.map e) (e ∘ x) := by
  funext j
  simp only [Function.comp_apply, tableEnvironment]
  split_ifs
  · rfl
  · simp only [List.getElem?_map]
    cases C[j - n]? <;> simp

namespace PolynomialCode

variable {A : Type*} [CommRing A] [DecidableEq A] [Algebra A ℝ] {n : ℕ}

theorem term_correct (p : PolynomialCode A n) (C : List A)
    (hC : ∀ a ∈ p.coefficients, a ∈ C) (x : Fin n → ℝ) :
    (p.term C).eval (tableEnvironment (C.map (algebraMap A ℝ)) x) =
      p.polynomial.eval₂ (algebraMap A ℝ) x := by
  have hc : ∀ a ∈ C,
      tableEnvironment (C.map (algebraMap A ℝ)) x (n + C.idxOf a) = algebraMap A ℝ a := by
    intro a ha
    simp [tableEnvironment, List.getElem?_map, List.getElem?_idxOf ha]
  induction p with
  | coeff a => simp [term, polynomial, Term.eval, hc a (hC a (by simp [coefficients]))]
  | var i => simp [term, polynomial, Term.eval, tableEnvironment_variable]
  | add p q hp hq =>
    have h₁ := hp (fun a ha => hC a (List.mem_append_left _ ha))
    have h₂ := hq (fun a ha => hC a (List.mem_append_right _ ha))
    simpa only [term, polynomial, Term.eval, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) h₁ h₂
  | mul p q hp hq =>
    have h₁ := hp (fun a ha => hC a (List.mem_append_left _ ha))
    have h₂ := hq (fun a ha => hC a (List.mem_append_right _ ha))
    simpa only [term, polynomial, Term.eval, MvPolynomial.eval₂_mul] using congrArg₂ (· * ·) h₁ h₂
  | neg p hp =>
    simpa only [term, polynomial, Term.eval, MvPolynomial.eval₂_neg] using
      congrArg Neg.neg (hp hC)

/-- Reification returns actual term data together with its actual ordered coefficients. -/
noncomputable def reify (p : PolynomialCode A n) : List A × Term :=
  (p.coefficients, p.term p.coefficients)

theorem reify_correct (p : PolynomialCode A n) (x : Fin n → ℝ) :
    p.reify.2.eval (tableEnvironment (p.reify.1.map (algebraMap A ℝ)) x) =
      p.polynomial.eval₂ (algebraMap A ℝ) x :=
  p.term_correct p.coefficients (fun _ h => h) x

end PolynomialCode
end RealAlgebraicEffective
