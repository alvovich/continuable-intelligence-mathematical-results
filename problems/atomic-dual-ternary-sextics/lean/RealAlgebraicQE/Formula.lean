import RealAlgebraicQE.Coefficients

/-! # Parameterized quantifier elimination over unchanged coefficients

The output syntax contains only polynomial comparisons and finite Boolean connectives. A
coefficient ring mapped to the reals is arbitrary. Its finite coefficient table is held fixed
through one-variable elimination; specialized zero polynomials and degree drops are handled
by the reused signed pseudo-remainder theorem.
-/

namespace RealAlgebraicQE

noncomputable section
universe u
open LeanEval.ProgramVerification.RealClosedFieldQE

/-- Finite Boolean polynomial sign conditions, without a quantifier constructor. -/
inductive PolynomialFormula (K : Type*) [CommRing K] (n : ℕ) where
  | lt : MvPolynomial (Fin n) K → PolynomialFormula K n
  | eq : MvPolynomial (Fin n) K → PolynomialFormula K n
  | fals : PolynomialFormula K n
  | imp : PolynomialFormula K n → PolynomialFormula K n → PolynomialFormula K n

namespace PolynomialFormula

variable {K : Type*} [CommRing K] [Algebra K ℝ] {n : ℕ}

/-- Satisfaction over the reals with the given coefficient embedding. -/
def Holds (x : Fin n → ℝ) : PolynomialFormula K n → Prop :=
  PolynomialFormula.rec (fun p => p.eval₂ (algebraMap K ℝ) x < 0)
    (fun p => p.eval₂ (algebraMap K ℝ) x = 0) False (fun _ _ p q => p → q)

/-- Exactly the finite set of coefficients used by the input formula. -/
def coefficients : PolynomialFormula K n → Finset K := by
  classical
  exact PolynomialFormula.rec (fun p => p.coeffs) (fun p => p.coeffs) ∅
    (fun _ _ left right => left ∪ right)

/-- Exact interpretation in the integer syntax using coefficient parameters. -/
theorem exists_integer_formula (p : PolynomialFormula K n) (C : Finset K)
    (hC : p.coefficients ⊆ C) :
    ∃ q : Formula, q.IsQF ∧ ∀ x,
      q.Holds (parameterEnvironment C x) ↔ p.Holds x := by
  classical
  induction p with
  | lt p =>
    obtain ⟨t, ht⟩ := exists_polynomial_term C p hC
    refine ⟨.lt t (.const 0), trivial, fun x => ?_⟩
    change t.eval (parameterEnvironment C x) < ((0 : ℤ) : ℝ) ↔
      p.eval₂ (algebraMap K ℝ) x < 0
    rw [ht, Int.cast_zero]
  | eq p =>
    obtain ⟨t, ht⟩ := exists_polynomial_term C p hC
    refine ⟨.eq t (.const 0), trivial, fun x => ?_⟩
    change t.eval (parameterEnvironment C x) = ((0 : ℤ) : ℝ) ↔
      p.eval₂ (algebraMap K ℝ) x = 0
    rw [ht, Int.cast_zero]
  | fals => exact ⟨.fals, trivial, fun _ => Iff.rfl⟩
  | imp p q hp hq =>
    obtain ⟨a, ha, hea⟩ := hp (fun c hc => hC (Finset.mem_union_left _ hc))
    obtain ⟨b, hb, heb⟩ := hq (fun c hc => hC (Finset.mem_union_right _ hc))
    exact ⟨.imp a b, ⟨ha, hb⟩, fun x => imp_congr (hea x) (heb x)⟩

/-- Decode a quantifier-free formula to genuine polynomials over the original coefficient ring. -/
def decode (C : Finset K) : Formula → PolynomialFormula K n :=
  Formula.rec (fun t u => .lt (termPolynomial C t - termPolynomial C u))
    (fun t u => .eq (termPolynomial C t - termPolynomial C u)) .fals
    (fun _ _ p q => .imp p q) (fun _ _ => .fals)

theorem holds_decode (C : Finset K) (q : Formula) (hq : q.IsQF) (x : Fin n → ℝ) :
    (decode C q).Holds x ↔ q.Holds (parameterEnvironment C x) := by
  induction q with
  | lt t u => simp [decode, Holds, Formula.Holds, eval_termPolynomial, sub_neg]
  | eq t u => simp [decode, Holds, Formula.Holds, eval_termPolynomial, sub_eq_zero]
  | fals => rfl
  | imp p q hp hq' => exact imp_congr (hp hq.1) (hq' hq.2)
  | all p _ => exact hq.elim

/-- Full one-variable projection, uniformly for every real parameter value and all coefficients. -/
theorem exists_projection (p : PolynomialFormula K (n + 1)) :
    ∃ q : PolynomialFormula K n, ∀ x,
      q.Holds x ↔ ∃ y : ℝ, p.Holds (Fin.cons y x) := by
  obtain ⟨a, ha, hea⟩ := p.exists_integer_formula p.coefficients (Finset.Subset.refl _)
  obtain ⟨b, hb, heb⟩ :=
    Submission.Helpers.eliminatesOne_of_signProjection
      (Submission.Helpers.signProjection_of_rootQueries Submission.Helpers.hasRootQueries) a ha
  refine ⟨decode p.coefficients b, fun x => ?_⟩
  rw [holds_decode _ b hb, heb]
  apply exists_congr
  intro y
  rw [← parameterEnvironment_cons]
  exact hea (Fin.cons y x)

/-- Universal elimination is the negated existential projection of the negated formula. -/
theorem exists_universal (p : PolynomialFormula K (n + 1)) :
    ∃ q : PolynomialFormula K n, ∀ x,
      q.Holds x ↔ ∀ y : ℝ, p.Holds (Fin.cons y x) := by
  classical
  obtain ⟨q, hq⟩ := exists_projection (.imp p .fals)
  refine ⟨.imp q .fals, fun x => ?_⟩
  change (¬ q.Holds x) ↔ _
  rw [hq]
  change (¬ ∃ y : ℝ, ¬ p.Holds (Fin.cons y x)) ↔ _
  simp only [not_exists, not_not]

end PolynomialFormula

/-- Arbitrary finite first-order formulas, with the number of free variables tracked in the type. -/
inductive QuantifiedFormula (K : Type u) [CommRing K] : ℕ → Type u
  | atom {n : ℕ} : PolynomialFormula K n → QuantifiedFormula K n
  | imp {n : ℕ} : QuantifiedFormula K n → QuantifiedFormula K n → QuantifiedFormula K n
  | all {n : ℕ} : QuantifiedFormula K (n + 1) → QuantifiedFormula K n

namespace QuantifiedFormula

variable {K : Type*} [CommRing K] [Algebra K ℝ]

/-- Finite-dimensional first-order semantics, with ordinary real quantification. -/
def Holds {n : ℕ} (x : Fin n → ℝ) (p : QuantifiedFormula K n) : Prop :=
  QuantifiedFormula.rec (motive := fun {n} _ => (Fin n → ℝ) → Prop)
    (fun p x => p.Holds x) (fun _ _ p q x => p x → q x)
    (fun _ p x => ∀ y : ℝ, p (Fin.cons y x)) p x

/-- Complete real quantifier elimination with coefficient preservation, without degree bounds. -/
theorem exists_quantifier_free {n : ℕ} (p : QuantifiedFormula K n) :
    ∃ q : PolynomialFormula K n, ∀ x, q.Holds x ↔ p.Holds x := by
  induction p with
  | atom p => exact ⟨p, fun _ => Iff.rfl⟩
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.imp a b, fun x => imp_congr (ha x) (hb x)⟩
  | all p hp =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := a.exists_universal
    exact ⟨b, fun x => (hb x).trans (forall_congr' fun y => ha (Fin.cons y x))⟩

/-- A logical choice of a proved quantifier-free formula; not an effective extraction algorithm. -/
def eliminate {n : ℕ} (p : QuantifiedFormula K n) : PolynomialFormula K n :=
  Classical.choose p.exists_quantifier_free

theorem holds_eliminate {n : ℕ} (p : QuantifiedFormula K n) (x : Fin n → ℝ) :
    p.eliminate.Holds x ↔ p.Holds x :=
  Classical.choose_spec p.exists_quantifier_free x

end QuantifiedFormula

end
end RealAlgebraicQE
