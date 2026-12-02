import RealAlgebraicEffective.CauchyData

/-! # Signed root-query data by direct composition

The owner `rootQuery_eq_cauchyIndex` already supplies the mathematical identity. The only
additional syntax operation is the usual structural derivative in the original ring language.
-/

namespace RealAlgebraicEffective.ExecutableQuery
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers Polynomial

/-- Differentiate only the distinguished variable; free parameters stay constant. -/
noncomputable def derivativeTerm : Term → Term
  | .var 0 => .const 1
  | .var (_ + 1) => .const 0
  | .const _ => .const 0
  | .add a b => .add (derivativeTerm a) (derivativeTerm b)
  | .mul a b => .add (.mul (derivativeTerm a) b) (.mul a (derivativeTerm b))
  | .neg a => .neg (derivativeTerm a)

theorem derivativeTerm_correct (p : Term) :
    termPoly (derivativeTerm p) = (termPoly p).derivative := by
  induction p with
  | var i => cases i <;> simp [derivativeTerm, termPoly]
  | const z => simp [derivativeTerm, termPoly]
  | add a b ha hb => simp only [derivativeTerm, termPoly, ha, hb, derivative_add]
  | mul a b ha hb => simp only [derivativeTerm, termPoly, ha, hb, derivative_mul]
  | neg a ha => simp only [derivativeTerm, termPoly, ha, derivative_neg]

noncomputable def rootTree (p q : Term) : Guarded ℚ := cauchyTree p (.mul (derivativeTerm p) q)

theorem rootTree_correct (p q : Term) (env : Env) :
    (rootTree p q).meaning env = rootQuery (termPoly p) (termPoly q) env := by
  rw [rootTree, cauchyTree_correct, rootQuery_eq_cauchyIndex]
  simp only [termPoly, derivativeTerm_correct, specialize, Polynomial.map_mul, derivative_map]

noncomputable def rootFiber (p q : Term) (r : ℚ) : Formula := (rootTree p q).fiber r

theorem rootFiber_isQF (p q : Term) (r : ℚ) : (rootFiber p q r).IsQF :=
  Guarded.fiber_isQF r (rootTree p q)

theorem rootFiber_holds (p q : Term) (r : ℚ) (env : Env) :
    (rootFiber p q r).Holds env ↔ rootQuery (termPoly p) (termPoly q) env = r := by
  rw [rootFiber, Guarded.fiber_holds, rootTree_correct]

theorem rootTree_realizes_finiteQF (p q : Term) :
    FiniteQFMap (fun env => rootQuery (termPoly p) (termPoly q) env) :=
  (Guarded.finiteQFMap (rootTree p q)).congr (rootTree_correct p q)

theorem root_evalExact {A : Type*} [Ring A] [LinearOrder A]
    (e : A →+* ℝ) (he : StrictMono e) (env : ℕ → A) (p q : Term) :
    (rootTree p q).evalExact env = some (rootQuery (termPoly p) (termPoly q) (e ∘ env)) := by
  rw [Guarded.evalExact_correct e he, rootTree_correct]

end RealAlgebraicEffective.ExecutableQuery
