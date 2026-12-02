import RealAlgebraicEffective.JumpData

/-! # Data-returning extraction of `finiteQF_cauchyIndex`

The two recursive branches and the reciprocal identity are exactly those of the existing
Projection proof. Only the finite guarded data are new; no Cauchy-index identity is reproved.
-/

namespace RealAlgebraicEffective.ExecutableQuery
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial
open ExecutableSupport

/-- Build both symbolic branches, retaining their real parameter guard as syntax. -/
noncomputable def cauchyAux : ℕ → Term → Term → Guarded ℚ
  | 0, _, _ => .leaf 0
  | fuel + 1, p, q =>
    if termDegree p = 0 then .leaf 0
    else
      let w := evenAux p (termDegree q + 1) q
      .branch (zeroGuard p) (zeroGuard_isQF p)
        (fun _ => cauchyAux fuel (eraseLeadingTerm p) q)
        (fun _ => Guarded.map₂ (· - ·) (jumpTree (.mul p w.remainder))
          (cauchyAux fuel w.remainder p))

theorem cauchyAux_correct (fuel : ℕ) (p q : Term) (hf : termDegree p < fuel)
    (env : Env) : (cauchyAux fuel p q).meaning env =
      cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly q)) := by
  classical
  induction fuel generalizing p q with
  | zero => omega
  | succ fuel ih =>
    by_cases hd : termDegree p = 0
    · have hr : (specialize env (termPoly p)).natDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact natDegree_map_le.trans ((termDegree_eq p).symm.trans hd).le
      simpa only [cauchyAux, hd, if_true, Guarded.meaning] using
        (cauchyIndex_of_natDegree_zero hr (specialize env (termPoly q))).symm
    have hp : 0 < termDegree p := Nat.pos_of_ne_zero hd
    have he := eraseLeadingTerm_degree_lt p hp
    have hechild : termDegree (eraseLeadingTerm p) < fuel := by omega
    let w := evenAux p (termDegree q + 1) q
    have hw : w.Correct p q := evenAux_correct p hp _ q (Nat.lt_succ_self _)
    have hr : termDegree w.remainder < termDegree p := by
      simpa only [termDegree_eq] using hw.2
    have hrchild : termDegree w.remainder < fuel := by omega
    simp only [cauchyAux, hd, if_false]
    change (if (zeroGuard p).Holds env then
      (cauchyAux fuel (eraseLeadingTerm p) q).meaning env else
      (Guarded.map₂ (· - ·) (jumpTree (.mul p w.remainder))
        (cauchyAux fuel w.remainder p)).meaning env) = _
    by_cases hc : coeffEval env (termPoly p).leadingCoeff = 0
    · rw [if_pos ((zeroGuard_holds p env).mpr hc), ih _ _ hechild,
        eraseLeadingTerm_specializes p env hc]
    · rw [if_neg (fun h => hc ((zeroGuard_holds p env).mp h)),
        Guarded.meaning_map₂, jumpTree_correct, ih _ _ hrchild]
      have hpos : 0 < coeffEval env (termPoly p).leadingCoeff ^ (2 * w.exponent) := by
        rw [pow_mul]
        exact pow_pos (sq_pos_of_ne_zero hc) w.exponent
      have hdiv := even_remainder_specializes p q w hw env
      have hrem : cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly q)) =
          cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly w.remainder)) := by
        calc
          _ = cauchyIndex (specialize env (termPoly p))
              (C (coeffEval env (termPoly p).leadingCoeff ^ (2 * w.exponent)) *
                specialize env (termPoly q)) :=
            (cauchyIndex_C_mul_pos _ _ hpos).symm
          _ = cauchyIndex (specialize env (termPoly p))
              (specialize env (termPoly p) * specialize env (termPoly w.quotient) +
                specialize env (termPoly w.remainder)) := by rw [hdiv]
          _ = cauchyIndex (specialize env (termPoly p))
              (specialize env (termPoly w.remainder)) := by rw [add_comm, cauchyIndex_add_mul]
      have hrec := cauchyIndex_reciprocal (specialize env (termPoly p))
        (specialize env (termPoly w.remainder))
      have hmul : specialize env (termPoly (.mul p w.remainder)) =
          specialize env (termPoly p) * specialize env (termPoly w.remainder) := by
        simp only [termPoly, specialize, Polynomial.map_mul]
      rw [hmul]
      linarith

/-- A total executable construction of the exact finite guarded Cauchy-index function. -/
noncomputable def cauchyTree (p q : Term) : Guarded ℚ := cauchyAux (termDegree p + 1) p q

theorem cauchyTree_correct (p q : Term) (env : Env) :
    (cauchyTree p q).meaning env =
      cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly q)) :=
  cauchyAux_correct _ p q (Nat.lt_succ_self _) env

/-- The original semantic endpoint is now witnessed by finite computed data. -/
theorem cauchyTree_realizes_finiteQF (p q : Term) :
    FiniteQFMap (fun env => cauchyIndex (specialize env (termPoly p))
      (specialize env (termPoly q))) :=
  (Guarded.finiteQFMap (cauchyTree p q)).congr (cauchyTree_correct p q)

noncomputable def cauchyFiber (p q : Term) (r : ℚ) : Formula := (cauchyTree p q).fiber r

theorem cauchyFiber_isQF (p q : Term) (r : ℚ) : (cauchyFiber p q r).IsQF :=
  Guarded.fiber_isQF r (cauchyTree p q)

theorem cauchyFiber_holds (p q : Term) (r : ℚ) (env : Env) :
    (cauchyFiber p q r).Holds env ↔
      cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly q)) = r := by
  rw [cauchyFiber, Guarded.fiber_holds, cauchyTree_correct]

noncomputable def cauchyValues (p q : Term) : List ℚ := (cauchyTree p q).values

theorem cauchyIndex_mem_values (p q : Term) (env : Env) :
    cauchyIndex (specialize env (termPoly p)) (specialize env (termPoly q)) ∈
      cauchyValues p q := by
  rw [← cauchyTree_correct p q env]
  exact Guarded.meaning_mem_values _ env

theorem cauchy_evalExact {A : Type*} [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (env : ℕ → A) (p q : Term) :
    (cauchyTree p q).evalExact env = some
      (cauchyIndex (specialize (e ∘ env) (termPoly p))
        (specialize (e ∘ env) (termPoly q))) := by
  rw [Guarded.evalExact_correct e he, cauchyTree_correct]

end RealAlgebraicEffective.ExecutableQuery
