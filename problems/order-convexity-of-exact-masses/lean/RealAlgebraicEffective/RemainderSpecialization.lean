import RealAlgebraicEffective.EvenPseudoRemainder

/-! # Exact specialization, including loss of the leading coefficient

The identity is unconditional in the real parameter valuation. The remainder-degree bound
relative to the specialized divisor is asserted only on its explicit nonzero-leading branch.
The complementary branch is the existing `eraseLead` reduction, returned in the same syntax.
-/

namespace RealAlgebraicEffective.ExecutableSupport
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial

/-- The returned identity holds at every real parameter valuation, including degree drops. -/
theorem even_remainder_specializes (p q : Term) (w : EvenRemainder)
    (hw : w.Correct p q) (env : Env) :
    C (coeffEval env (termPoly p).leadingCoeff ^ (2 * w.exponent)) *
        specialize env (termPoly q) =
      specialize env (termPoly p) * specialize env (termPoly w.quotient) +
        specialize env (termPoly w.remainder) := by
  have h := congrArg (fun f => specialize env f) hw.1
  simpa only [specialize, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    map_pow, Polynomial.map_pow] using h

/-- No generic-position assumption: the nonzero-leading branch is explicit. -/
theorem specialized_remainder_degree (p q : Term) (w : EvenRemainder)
    (hw : w.Correct p q) (env : Env)
    (hguard : coeffEval env (termPoly p).leadingCoeff ≠ 0) :
    (specialize env (termPoly w.remainder)).natDegree <
      (specialize env (termPoly p)).natDegree := by
  change ((termPoly w.remainder).map (coeffEval env)).natDegree <
    ((termPoly p).map (coeffEval env)).natDegree
  rw [natDegree_map_of_leadingCoeff_ne_zero _ hguard]
  exact natDegree_map_le.trans_lt hw.2

/-- Return the already existing leading-term erasure as original syntax. -/
noncomputable def eraseLeadingTerm (t : Term) : Term :=
  .add t (.neg (.mul (leadingTerm t) (termPower (.var 0) (termDegree t))))

theorem eraseLeadingTerm_correct (t : Term) :
    termPoly (eraseLeadingTerm t) = (termPoly t).eraseLead := by
  simp only [eraseLeadingTerm, termPoly, leadingTerm_correct, termPower_correct,
    termDegree_eq, ← sub_eq_add_neg]
  exact (eq_sub_iff_add_eq.mpr (eraseLead_add_C_mul_X_pow (termPoly t))).symm

/-- On the vanishing-leading branch erasure preserves the actual specialized polynomial. -/
theorem eraseLeadingTerm_specializes (t : Term) (env : Env)
    (hguard : coeffEval env (termPoly t).leadingCoeff = 0) :
    specialize env (termPoly (eraseLeadingTerm t)) = specialize env (termPoly t) := by
  have h := congrArg (fun f => specialize env f) (eraseLead_add_C_mul_X_pow (termPoly t))
  rw [eraseLeadingTerm_correct]
  simpa only [specialize, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    hguard, map_zero, zero_mul, add_zero] using h

/-- The complementary branch strictly lowers degree whenever a positive degree was present. -/
theorem zero_leading_specialization_degree_lt (t : Term) (env : Env)
    (hguard : coeffEval env (termPoly t).leadingCoeff = 0) (hp : 0 < termDegree t) :
    (specialize env (termPoly t)).natDegree < termDegree t := by
  rw [termDegree_eq] at hp ⊢
  exact natDegree_map_lt' hguard hp

/-- The procedure returns `none` exactly outside its inherited positive-degree contract. -/
theorem evenPseudoRemainder_none_iff (p q : Term) :
    evenPseudoRemainder p q = none ↔ (termPoly p).natDegree = 0 := by
  simp [evenPseudoRemainder, termDegree_eq]

/-- The produced data instantiate precisely the accepted Projection existential endpoint. -/
theorem evenPseudoRemainder_projection (p q : Term) (hp : 0 < (termPoly p).natDegree) :
    ∃ w, evenPseudoRemainder p q = some w ∧
      C ((termPoly p).leadingCoeff ^ (2 * w.exponent)) * termPoly q =
        termPoly p * termPoly w.quotient + termPoly w.remainder ∧
      (termPoly w.remainder).natDegree < (termPoly p).natDegree :=
  evenPseudoRemainder_complete p q hp

end RealAlgebraicEffective.ExecutableSupport
