import RealAlgebraicQE.Projection
import Mathlib.Data.Fin.Tuple.Basic

/-! # Exact coefficient parameters for the integer-language QE theorem

A finite polynomial formula may have arbitrary coefficients in a ring mapped to the reals.
Its finitely many used coefficients are parameters, never rational approximations. This module
encodes them after the ordinary variables and decodes quantifier-free output back into the same
coefficient ring. No assumption on specialized degrees is imposed.
-/

namespace RealAlgebraicQE

noncomputable section
open MvPolynomial
open LeanEval.ProgramVerification.RealClosedFieldQE

variable {K : Type*} [CommRing K] [Algebra K ℝ]

/-- A coefficient's position in the finite table; unused coefficients have no semantic role. -/
def coefficientIndex (C : Finset K) (c : K) : ℕ := by
  classical
  exact if h : c ∈ C then (Fintype.equivFin C ⟨c, h⟩).val else 0

/-- Total decoding of the finite coefficient table, with zero beyond its end. -/
def coefficientAt (C : Finset K) (j : ℕ) : K :=
  if h : j < Fintype.card C then ((Fintype.equivFin C).symm ⟨j, h⟩).val else 0

omit [Algebra K ℝ] in
theorem coefficientAt_index (C : Finset K) (c : K) (hc : c ∈ C) :
    coefficientAt C (coefficientIndex C c) = c := by
  rw [coefficientIndex, dif_pos hc, coefficientAt,
    dif_pos (Fintype.equivFin C ⟨c, hc⟩).isLt]
  exact congrArg Subtype.val ((Fintype.equivFin C).symm_apply_apply ⟨c, hc⟩)

/-- A real environment containing the ordinary variables followed by exact coefficients. -/
def parameterEnvironment {n : ℕ} (C : Finset K) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then x ⟨j, h⟩ else algebraMap K ℝ (coefficientAt C (j - n))

theorem parameterEnvironment_variable {n : ℕ} (C : Finset K) (x : Fin n → ℝ)
    (i : Fin n) : parameterEnvironment C x i.val = x i := by
  simp [parameterEnvironment, i.isLt]

theorem parameterEnvironment_coefficient {n : ℕ} (C : Finset K) (x : Fin n → ℝ)
    (c : K) (hc : c ∈ C) :
    parameterEnvironment C x (n + coefficientIndex C c) = algebraMap K ℝ c := by
  simp [parameterEnvironment, coefficientAt_index C c hc]

theorem parameterEnvironment_cons {n : ℕ} (C : Finset K) (x : Fin n → ℝ) (y : ℝ) :
    parameterEnvironment C (Fin.cons y x) = cons y (parameterEnvironment C x) := by
  funext j
  cases j with
  | zero => simp [parameterEnvironment, cons]
  | succ j =>
    by_cases hj : j < n
    · simp [parameterEnvironment, cons, hj, Fin.cons]
    · simp [parameterEnvironment, cons, hj, Nat.succ_sub_succ_eq_sub]

/-- Exact reification of every polynomial whose coefficients occur in the finite table. -/
theorem exists_polynomial_term {n : ℕ} (C : Finset K) (p : MvPolynomial (Fin n) K)
    (hp : p.coeffs ⊆ C) :
    ∃ t : Term, ∀ x : Fin n → ℝ,
      t.eval (parameterEnvironment C x) = p.eval₂ (algebraMap K ℝ) x := by
  classical
  induction p using MvPolynomial.induction_on'' with
  | C c =>
    by_cases hc : c = 0
    · subst c
      exact ⟨.const 0, fun _ => by simp [Term.eval]⟩
    · have hcC : c ∈ C := hp (by simp [MvPolynomial.coeffs_C, hc])
      exact ⟨.var (n + coefficientIndex C c), fun x => by
        simpa [Term.eval] using parameterEnvironment_coefficient C x c hcC⟩
  | mul_X p i ih =>
    obtain ⟨t, ht⟩ := ih (by simpa only [coeffs_mul_X] using hp)
    refine ⟨.mul t (.var i.val), fun x => ?_⟩
    change t.eval (parameterEnvironment C x) * parameterEnvironment C x i.val = _
    rw [ht, parameterEnvironment_variable]
    simp
  | monomial_add d c p hd hc ihp ihm =>
    have hs : (monomial d c : MvPolynomial (Fin n) K).coeffs ∪ p.coeffs ⊆ C := by
      simpa only [coeffs_add (disjoint_support_monomial hd hc)] using hp
    obtain ⟨t, ht⟩ := ihm (fun c hc => hs (Finset.mem_union_left _ hc))
    obtain ⟨u, hu⟩ := ihp (fun c hc => hs (Finset.mem_union_right _ hc))
    exact ⟨.add t u, fun x => by
      change t.eval (parameterEnvironment C x) + u.eval (parameterEnvironment C x) = _
      rw [ht, hu]
      simp⟩

/-- Substitution of every output variable by a polynomial over the original coefficients. -/
def environmentPolynomial {n : ℕ} (C : Finset K) (j : ℕ) : MvPolynomial (Fin n) K :=
  if h : j < n then X ⟨j, h⟩ else MvPolynomial.C (coefficientAt C (j - n))

theorem eval_environmentPolynomial {n : ℕ} (C : Finset K) (x : Fin n → ℝ) (j : ℕ) :
    (environmentPolynomial C j).eval₂ (algebraMap K ℝ) x = parameterEnvironment C x j := by
  unfold environmentPolynomial parameterEnvironment
  split_ifs <;> simp

/-- A syntactic term is decoded to a genuine polynomial, not a quantified relation. -/
def termPolynomial {n : ℕ} (C : Finset K) : Term → MvPolynomial (Fin n) K :=
  Term.rec (environmentPolynomial C) (fun k => MvPolynomial.C (k : K))
    (fun _ _ t u => t + u) (fun _ _ t u => t * u) (fun _ t => -t)

theorem eval_termPolynomial {n : ℕ} (C : Finset K) (x : Fin n → ℝ) (t : Term) :
    (termPolynomial C t).eval₂ (algebraMap K ℝ) x = t.eval (parameterEnvironment C x) := by
  induction t with
  | var j => exact eval_environmentPolynomial C x j
  | const k =>
    rw [termPolynomial, Term.eval, eval₂_C]
    simp
  | add t u ht hu =>
    change (termPolynomial C t + termPolynomial C u).eval₂ (algebraMap K ℝ) x =
      t.eval (parameterEnvironment C x) + u.eval (parameterEnvironment C x)
    simpa only [MvPolynomial.eval₂_add] using congrArg₂ (· + ·) ht hu
  | mul t u ht hu =>
    change (termPolynomial C t * termPolynomial C u).eval₂ (algebraMap K ℝ) x =
      t.eval (parameterEnvironment C x) * u.eval (parameterEnvironment C x)
    simpa only [MvPolynomial.eval₂_mul] using congrArg₂ (· * ·) ht hu
  | neg t ht =>
    change (-termPolynomial C t).eval₂ (algebraMap K ℝ) x =
      -t.eval (parameterEnvironment C x)
    simpa only [MvPolynomial.eval₂_neg] using congrArg Neg.neg ht

end
end RealAlgebraicQE
