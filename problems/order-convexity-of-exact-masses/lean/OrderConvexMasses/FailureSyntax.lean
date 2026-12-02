import AdiabaticPositivity.CoefficientQE
import OrderConvexMasses.Finite

/-! # Exact real polynomial formulas for finite Gram witnesses -/

namespace OrderConvexMasses.Syntax

open Matrix
open scoped ComplexOrder MatrixOrder
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax
open RealAlgebraicEffective.FiniteQuantification
open AdiabaticPositivity.QE

private def adjointTerms {m n : ℕ} (M : Rect m n) : Rect n m := fun i j => (M j i).conj

private theorem eval_adjointTerms {m n : ℕ} (M : Rect m n) (env : ℕ → ℝ) :
    evalRect (adjointTerms M) env = (evalRect M env)ᴴ := by
  ext i j
  simp [adjointTerms, evalRect_apply]

def gramTerms {q : ℕ} (M : Rect q q) : Rect q q := rectMul (adjointTerms M) M

theorem eval_gramTerms {q : ℕ} (M : Rect q q) (env : ℕ → ℝ) :
    evalRect (gramTerms M) env = (evalRect M env)ᴴ * evalRect M env := by
  rw [gramTerms, evalRect_mul, eval_adjointTerms]

private def traceTerms {q : ℕ} (M : Rect q q) : ComplexTerm :=
  ComplexTerm.sum q fun i => M i i

private theorem eval_traceTerms {q : ℕ} (M : Rect q q) (env : ℕ → ℝ) :
    (traceTerms M).eval env = (evalRect M env).trace := by
  simp [traceTerms, Matrix.trace, evalRect_apply]

def phi {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (G : Fin s → Rect q q) : FormulaData :=
  allFinite k fun j =>
    .eq ((ComplexTerm.sum s fun i => traceTerms (rectMul (F j i) (gramTerms (G i)))).re) (Y j)

theorem phi_holds {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (G : Fin s → Rect q q) (env : ℕ → ℝ) :
    (phi F Y G).raw.Holds env ↔
      Represents (fun j i => evalRect (F j i) env) (fun j => (Y j).raw.eval env)
        (fun i => (evalRect (G i) env)ᴴ * evalRect (G i) env) := by
  rw [phi, allFinite_holds]
  refine Iff.trans ?_ (and_iff_right fun i => (Matrix.posSemidef_conjTranspose_mul_self
    (evalRect (G i) env)).nonneg).symm
  apply forall_congr'
  intro j
  let T := (ComplexTerm.sum s fun i => traceTerms (rectMul (F j i) (gramTerms (G i))))
  change T.re.raw.eval env = _ ↔ _
  change (T.eval env).re = _ ↔ _
  simp [T, eval_traceTerms, evalRect_mul, eval_gramTerms, Complex.re_sum, pair]

def updatedTerms {q : ℕ} (U : Rect q q) (u : Fin q → ComplexTerm) : Rect q q :=
  fun i j => (gramTerms U i j).add ((u i).mul (u j).conj)

theorem eval_updatedTerms {q : ℕ} (U : Rect q q) (u : Fin q → ComplexTerm) (env : ℕ → ℝ) :
    evalRect (updatedTerms U u) env =
      (evalRect U env)ᴴ * evalRect U env + outer (fun j => (u j).eval env) := by
  ext i j
  have h := congrArg (fun M => M i j) (eval_gramTerms U env)
  change evalRect (updatedTerms U u) env i j = _
  rw [Matrix.add_apply, ← h]
  simp [evalRect_apply, updatedTerms, outer, Matrix.vecMulVec_apply]

def gapTerms {q : ℕ} (V : Rect q q) (Z : Rect q q) : Rect q q :=
  fun i j => (gramTerms V i j).add (Z i j).neg

theorem eval_gapTerms {q : ℕ} (V Z : Rect q q) (env : ℕ → ℝ) :
    evalRect (gapTerms V Z) env = (evalRect V env)ᴴ * evalRect V env - evalRect Z env := by
  ext i j
  rw [Matrix.sub_apply, ← congrArg (fun M => M i j) (eval_gramTerms V env)]
  simp [gapTerms, evalRect_apply, sub_eq_add_neg]

end OrderConvexMasses.Syntax
