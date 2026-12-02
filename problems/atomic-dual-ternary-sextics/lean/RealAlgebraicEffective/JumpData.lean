import RealAlgebraicEffective.CoefficientGuards

/-! # Executable guarded polynomial jump sum

This extracts `finiteQF_polyJumpSum`: the leading coefficient is tested by its actual formula;
if it vanishes, the existing erasure branch is followed. No parameter valuation is sampled.
-/

namespace RealAlgebraicEffective.ExecutableQuery
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial
open ExecutableSupport

/-- The finite tree is constructed from exact degree and coefficient expressions. -/
noncomputable def jumpAux : ℕ → Term → Guarded ℚ
  | 0, _ => .leaf 0
  | fuel + 1, p =>
    if termDegree p = 0 then .leaf 0
    else .branch (zeroGuard p) (zeroGuard_isQF p)
      (fun _ => jumpAux fuel (eraseLeadingTerm p))
      (fun _ => if Odd (termDegree p) then signTree p else .leaf 0)

theorem jumpAux_correct (fuel : ℕ) (p : Term) (hf : termDegree p < fuel) (env : Env) :
    (jumpAux fuel p).meaning env = polyJumpSum (specialize env (termPoly p)) := by
  classical
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    by_cases hd : termDegree p = 0
    · have hr : (specialize env (termPoly p)).natDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact natDegree_map_le.trans ((termDegree_eq p).symm.trans hd).le
      simp [jumpAux, hd, Guarded.meaning, polyJumpSum_eq, hr]
    have hp : 0 < termDegree p := Nat.pos_of_ne_zero hd
    have he := eraseLeadingTerm_degree_lt p hp
    have hchild : termDegree (eraseLeadingTerm p) < fuel := by omega
    simp only [jumpAux, hd, if_false, Guarded.meaning]
    by_cases hc : coeffEval env (termPoly p).leadingCoeff = 0
    · rw [if_pos ((zeroGuard_holds p env).mpr hc)]
      change (jumpAux fuel (eraseLeadingTerm p)).meaning env = _
      rw [ih _ hchild, eraseLeadingTerm_specializes p env hc]
    · rw [if_neg (fun h => hc ((zeroGuard_holds p env).mp h))]
      have hdeg : (specialize env (termPoly p)).natDegree = termDegree p := by
        rw [termDegree_eq]
        exact natDegree_map_of_leadingCoeff_ne_zero _ hc
      have hlc : (specialize env (termPoly p)).leadingCoeff =
          coeffEval env (termPoly p).leadingCoeff :=
        leadingCoeff_map_of_leadingCoeff_ne_zero _ hc
      rw [polyJumpSum_eq, hdeg, hlc]
      by_cases ho : Odd (termDegree p)
      · simpa only [if_pos ho, Guarded.meaning] using signTree_correct p env
      · simp [ho]

/-- The sufficient recursion depth is derived from the exact polynomial degree. -/
noncomputable def jumpTree (p : Term) : Guarded ℚ := jumpAux (termDegree p + 1) p

theorem jumpTree_correct (p : Term) (env : Env) :
    (jumpTree p).meaning env = polyJumpSum (specialize env (termPoly p)) :=
  jumpAux_correct _ p (Nat.lt_succ_self _) env

end RealAlgebraicEffective.ExecutableQuery
